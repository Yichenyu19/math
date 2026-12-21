"""核对当前提交的发布清单及实际工作区字节。只读，不访问网络。"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MANIFEST = "PUBLIC_SHA256SUMS.txt"


def git(*args: str, data: bytes = b"") -> bytes:
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data)


def main() -> None:
    commit = git("rev-parse", "HEAD").decode("ascii").strip()
    entries = git("ls-tree", "-rz", commit).split(b"\0")
    objects = {}
    for entry in filter(None, entries):
        header, name = entry.split(b"\t", 1)
        mode, kind, oid = header.split()
        if kind != b"blob" or mode not in (b"100644", b"100755"):
            raise SystemExit(f"Unexpected object: {name!r}")
        objects[name.decode("utf-8")] = oid

    recorded = git("cat-file", "blob", f"{commit}:{MANIFEST}")
    if (ROOT / MANIFEST).read_bytes() != recorded:
        raise SystemExit("Working manifest differs from HEAD")
    objects.pop(MANIFEST)
    expected = {}
    for line in recorded.decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if not re.fullmatch("[0-9a-f]{64}", digest) or name in expected:
            raise SystemExit(f"Invalid or duplicate entry: {name!r}")
        expected[name] = digest
    if expected.keys() != objects.keys():
        raise SystemExit(f"Manifest coverage differs: {expected.keys() ^ objects.keys()}")

    # 分批读取对象，避免为每个文件启动独立的 Git 进程。
    names = sorted(objects)
    errors = []
    for start in range(0, len(names), 64):
        batch = names[start:start + 64]
        request = b"".join(objects[name] + b"\n" for name in batch)
        output = git("cat-file", "--batch", data=request)
        pos = 0
        for name in batch:
            end = output.index(b"\n", pos)
            oid, kind, size = output[pos:end].split()
            pos = end + 1
            blob = output[pos:pos + int(size)]
            pos += int(size) + 1
            if (oid != objects[name] or kind != b"blob"
                    or sha256(blob).hexdigest() != expected[name]):
                errors.append(f"Git object: {name}")
            file = ROOT / name
            if (file.is_symlink() or not file.is_file()
                    or sha256(file.read_bytes()).hexdigest() != expected[name]):
                errors.append(f"Working file: {name}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"PASS {len(names)} tracked files at {commit} (manifest excluded)")


if __name__ == "__main__":
    main()
