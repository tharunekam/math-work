"""Check an immutable adaptive boundary group with native Lean and archive its sources and receipts."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time

PROOF_COMMIT = "23307f8a60e05ceb8b28e91917fa3fc503b493ca"
CORE_SHA256 = "59d41ff9bf19b873f8a0998ab4606da8292f94d90d104f2082ebb777a0e5887a"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")


def compile_file(source, native, lean, logs):
    stem = logs / source.stem
    args = [lean, "-j1", "-M", "5200", "-DwarningAsError=true", "--root=" + str(native),
            "-o", str(source.with_suffix(".olean")), str(source)]
    stem.with_suffix(".command").write_text(subprocess.list2cmdline(args) + "\n", encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(native))
    start = time.monotonic()
    with stem.with_suffix(".stdout").open("wb") as stdout, stem.with_suffix(".stderr").open("wb") as stderr:
        rc = subprocess.run(args, env=env, stdout=stdout, stderr=stderr, check=False).returncode
    stem.with_suffix(".exit").write_text(str(rc) + "\n", encoding="ascii")
    print(f"{source.stem}: exit {rc} in {time.monotonic() - start:.1f}s", flush=True)
    if rc:
        print(stem.with_suffix(".stdout").read_text(encoding="utf-8", errors="replace")[-6000:], flush=True)
        print(stem.with_suffix(".stderr").read_text(encoding="utf-8", errors="replace")[-6000:], file=sys.stderr)
        raise subprocess.CalledProcessError(rc, args)
    return stem.with_suffix(".stdout").read_text(encoding="utf-8")


def main():
    group_id, lean = sys.argv[1:]
    work, native, results = (Path(d).resolve() for d in ("work", "native", "results"))
    logs = results / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    (results / "source-commit").write_text(PROOF_COMMIT + "\n", encoding="ascii")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    (results / "lean-version.txt").write_text(version + "\n", encoding="utf-8")
    actual = subprocess.check_output(["git", "-C", work, "rev-parse", "HEAD"], text=True).strip()
    if actual != PROOF_COMMIT:
        raise ValueError("unexpected source checkout " + actual)
    root_dir = work / "research/math-fleet/workers"
    src = root_dir / "w406/zero/frontier"
    original = root_dir / "w114/runs/20261205-erdos1052-43-certificate/development/ZeroThree.lean"
    core = native / "MathFleet/W114/ZeroThree.lean"
    plan = json.loads((src / "reflection/remaining-groups.json").read_bytes())
    group = next(g for g in plan["groups"] if g["id"] == group_id)
    if group_id == "prime61_113":
        raise ValueError("root 4922 has a separate joint transport check")
    subprocess.run([sys.executable, src / "reflection/make_checker.py", original, core], check=True)
    core.write_bytes(core.read_bytes().replace(b"\r\n", b"\n"))
    if hashlib.sha256(core.read_bytes()).hexdigest() != CORE_SHA256:
        raise ValueError("original reflected core differs")
    trees = results / "trees.json"
    with trees.open("wb") as out:
        subprocess.run(["node", src / "render_reflected.cjs", work, native,
                        group["root_csv"], "128", "8"], stdout=out, check=True)
    seen = json.loads(trees.read_bytes())
    if sorted(x["index"] for x in seen) != group["roots"] or any(
        sum(x[key] for x in seen) != group[total] for key, total in (("nodes", "states"), ("modules", "modules"))
    ):
        raise ValueError("group differs from the immutable source plan")
    lines = []
    for source in sorted(native.rglob("*.lean")):
        data = source.read_bytes()
        if b"\r\n" in data:
            raise ValueError("unexpected carriage return in generated source " + str(source))
        relative = source.relative_to(native.parent).as_posix()
        lines.append(f"{hashlib.sha256(data).hexdigest()}  {relative}\n")
    (results / "files.sha256").write_text("".join(lines), encoding="utf-8", newline="\n")
    compile_file(core, native, lean, logs)
    verified = []
    certified = native / "MathFleet/W406/Certified"
    for index in group["roots"]:
        base = f"Boundary{index:04d}"
        blocks = sorted(certified.glob(base + "Block*.lean"))
        if not blocks:
            raise ValueError("missing blocks for " + base)
        for source in blocks:
            compile_file(source, native, lean, logs)
        stdout = compile_file(certified / (base + ".lean"), native, lean, logs)
        theorem = "MathFleet.W406.Certified." + base
        match = re.search(re.escape("'" + theorem + "'") + r" depends on axioms:\s*\[([^]]*)\]", stdout)
        if not match:
            raise ValueError("missing axiom report for " + theorem)
        axioms = {v.strip() for v in match[1].split(",") if v.strip()}
        if not axioms <= ALLOWED:
            raise ValueError("unexpected axioms for " + theorem)
        verified.append({"root": index, "theorem": theorem, "axioms": sorted(axioms), "exit": 0})
        write_json(results / "verified-roots.json", verified)
    with tarfile.open(results / "verified-modules.tar.gz", "w:gz", compresslevel=3) as archive:
        archive.add(native / "MathFleet", arcname="MathFleet")
    (results / "exit").write_text("0\n", encoding="ascii")


if __name__ == "__main__":
    main()
