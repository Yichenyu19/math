"""在干净的项目输出目录中构建并复放特征二定理。"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / "finite-field-prime-values/formalization"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {
    "BHQ4.weilKloostermanAll_holds",
    "BHQ4.q4_main_asymptotic_unconditional",
    "BHQ4.q4_main_asymptotic_F2_unconditional",
    "BHQ4.q4_exists_irreducible_eventually_unconditional",
    "BHQ4.q4_general_asymptotic_unconditional",
    "BHQ4.q4_general_asymptotic_unconditional_ratFunc",
    "BHQ4.q4_general_exists_irreducible_eventually_unconditional",
    "BHFF.HQF2ZeroWeil.hq_f2_zero_weil_exists_simultaneous_irred",
    "BHFF.HQF2ZeroWeil.hq_f2_zero_weil_card_simultaneous_irred",
    "BHFF.HQF2ZeroWeil.hq_f2_zero_weil_infinite_simultaneous_irred",
}


def check_reports(text):
    if re.search(r"sorryAx|uses .sorry.|PANIC|error:", text):
        raise ValueError("Unexpected diagnostic")
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if len(reports) != len(NAMES) or {name for name, _ in reports} != NAMES:
        raise ValueError("Missing, duplicate or unexpected axiom report")
    for name, items in reports:
        if {item.strip() for item in items.split(",")} != STANDARD:
            raise ValueError(f"Unexpected dependencies for {name}: {items}")


def imports():
    # 仅下载 VerifyBH 实际使用的 Mathlib 模块及其依赖。
    todo, seen, upstream = ["VerifyBH"], set(), set()
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        source = ROOT.joinpath(*mod.split(".")).with_suffix(".lean")
        for dep in re.findall(r"^import +([\w.]+)", source.read_text(encoding="utf-8"), re.M):
            if dep.startswith("Mathlib."):
                upstream.add(dep)
            elif dep not in {"Lean", "Std", "Init"}:
                todo.append(dep)
    if not upstream:
        raise ValueError("No Mathlib imports detected")
    print(f"{len(seen)} project modules including VerifyBH, {len(upstream)} Mathlib roots")
    return sorted(upstream)


def execute(*args, log=None):
    print("+", *args, flush=True)
    if log is None:
        subprocess.run(args, cwd=ROOT, check=True)
        return
    with log.open("w", encoding="utf-8") as output:
        run = subprocess.run(args, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf-8")
    print(text[-3000:] if run.returncode else text[-800:], flush=True)
    run.check_returncode()
    if re.search(r"sorryAx|uses .sorry.|PANIC|\berror:", text):
        raise ValueError(f"Unexpected diagnostic in {log.name}")
    return text


def main():
    logs = Path(sys.argv[1]).resolve()
    logs.mkdir(parents=True, exist_ok=True)
    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != "leanprover/lean4:v4.34.1":
        raise ValueError(tc)
    execute("sha256sum", "--quiet", "-c", "SHA256SUMS")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    revs = {p["name"]: p["rev"] for p in manifest["packages"]}
    if revs.get("mathlib") != MATHLIB:
        raise ValueError("Mathlib pin changed")
    execute("elan", "toolchain", "install", tc)
    execute("lean", "--version", log=logs / "version.txt")
    execute("git", "clone", "--quiet", "--depth=1", "--branch", "v4.34.1",
            "https://github.com/leanprover-community/mathlib4.git", ".lake/packages/mathlib")
    execute("lake", "exe", "cache", "get", *imports(), log=logs / "cache.txt")
    for name, rev in revs.items():
        got = subprocess.check_output(["git", "-C", f".lake/packages/{name}", "rev-parse", "HEAD"],
                                      cwd=ROOT, text=True).strip()
        if got != rev:
            raise ValueError(f"Revision mismatch for {name}")
    if any((ROOT / ".lake/build").rglob("*.olean")):
        raise RuntimeError("Project cache is not empty")
    execute("lake", "--no-ansi", "build", "+VerifyBH:olean", log=logs / "build.txt")
    check_reports(execute("lake", "env", "lean", "--trust=0", "VerifyBH.lean",
                          log=logs / "endpoints.txt"))
    result = execute("lake", "env", "leanchecker", "--fresh", "--verbose", "VerifyBH",
                     log=logs / "replay.txt")
    if "replaying VerifyBH with --fresh" not in result:
        raise RuntimeError("No fresh replay record")
    execute("git", "diff", "--exit-code")
    execute("sha256sum", "--quiet", "-c", "SHA256SUMS")
    receipt = {"commit": os.environ["GITHUB_SHA"], "toolchain": tc, "dependencies": revs,
               "manifest": hashlib.sha256((ROOT / "SHA256SUMS").read_bytes()).hexdigest(),
               "endpoints": sorted(NAMES), "fresh_replay": True}
    (logs / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("PASS VerifyBH: 10 axiom reports and fresh kernel replay")


if __name__ == "__main__":
    main()
