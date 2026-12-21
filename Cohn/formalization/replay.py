"""使用 Lake 已解析的依赖，在空目录逐个核验本项目源码。"""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

root = Path(__file__).resolve().parent
cfg = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
mods = cfg["lean_lib"][0]["roots"]
program = shutil.which("lean")
if not program:
    raise SystemExit("Missing Lean. Run this file with lake env python3 replay.py")
build = Path(tempfile.mkdtemp(prefix=cfg["name"] + "-"))
env = os.environ.copy()
# Lake 默认把上游依赖放在项目目录内。只保留依赖目录，排除已有项目构建。
packages = (root / ".lake" / "packages").resolve()
paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
upstream = [str(p) for p in paths if p.is_relative_to(packages) or not p.is_relative_to(root)]
env["LEAN_PATH"] = os.pathsep.join([str(build)] + upstream)
sys.stdout.reconfigure(encoding="utf-8", errors="strict")
expected = {"propext", "Classical.choice", "Quot.sound"}

def call(args):
    task = subprocess.run([program, *args], cwd=build, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace")
    s = task.stdout
    if task.returncode or re.search(r"sorryAx|uses .sorry.|PANIC|\berror:", s):
        print(s)
        raise SystemExit("Lean failed: " + " ".join(args))
    for group in re.findall(r"depends on axioms:\s*\[([^\]]+)\]", s):
        if not set(group.split(", ")).issubset(expected):
            raise SystemExit("Unexpected axioms: " + group)
    return s

version = call(["--version"]).strip()
if "4.24.0," not in version or "797c613eb9b6" not in version:
    raise SystemExit("Expected the official Lean 4.24.0 release")
print(version)
print("Fresh local build. External dependencies supplied through Lake.")
if len(set(mods)) != len(mods) or not mods:
    raise SystemExit("Invalid module order")
src_names = [m + ".lean" for m in mods] + ["Verify.lean", "KernelReplay.lean"]
if {p.name for p in root.glob("*.lean")} != set(src_names):
    raise SystemExit("Top-level Lean files do not match the manifest")
for name in src_names:
    shutil.copyfile(root / name, build / name)
    data = (build / name).read_bytes()
    print(hashlib.sha256(data).hexdigest(), name)
for m in mods:
    log = call(["--trust=0", "-j2", "-o", m + ".olean", m + ".lean"])
    if "warning:" in log:
        print(log)
        raise SystemExit("Unexpected warning in " + m)
    print("PASS", m, flush=True)
audit = call(["--trust=0", "-j2", "Verify.lean"])
print(audit)
if "warning:" in audit:
    raise SystemExit("Verify.lean warning")
direct = re.findall(r"^#print axioms ([\w.]+)\s*$", (root / "Verify.lean").read_text(encoding="utf-8"), re.M)
if not direct:
    raise SystemExit("Missing endpoint audit")
for name in direct:
    if not any("'" + name + "' " + token in audit for token in
               ["depends on axioms:", "does not depend on any axioms"]):
        raise SystemExit("Missing axiom report for " + name)
print("PASS Verify.lean", flush=True)
# 两个历史模块含同名的编译器内部声明，先单独重放它们。
groups = [mods]
if "PhaseMass" in mods:
    first = ["PhaseMass", "Crossing"]
    groups = [first, [m for m in mods if m not in first]]
for group in groups:
    outcome = call(["-j2", "--run", "KernelReplay.lean", *group])
    print(outcome)
    if ("Local axioms 0." not in outcome or
        f"PASS Lean.Environment.replay ({len(group)} local modules)" not in outcome):
        raise SystemExit("Kernel replay incomplete")
print("PASS fresh build, endpoint audit and kernel replay.")
