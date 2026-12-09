"""Replay the prime-half application with the original registered R1 and its full pinned imports."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path.cwd()
WORK = ROOT / "work"
FORMAL = ROOT / "formal"
UPSTREAM = ROOT / "upstream"
OUT = ROOT / "results"
LOADER = ROOT / "loader" / "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
LOADER_HEAD = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
UPSTREAM_HEAD = "c1882668d352f15e95a738eca70988fa54994827"
FORMAL_HEAD = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_HEAD = "0df444a360eaa60ab8c11dca51a86af692955474"
R1 = "reductions/Erdos1052.erdos_1052.R1.lean"
R1_BLOB = "10c01c7ff558c9e08596993653aaa0a764ad4189"
R1_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1"
REQUEST = "verification/erdos1052/level24/prime-halves/unitary-4b3c/request.json"
PINS = "verification/erdos1052/level24/common-successor/canonical-request.json"
EXTRA = {"OddPowerSeedLift": ("verification/erdos1052/coprime-cofactors/session-be95/power/OddPowerSeedLift.lean", "a0cfc00b9d061e721d276c825aab1fb2e998bf38")}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def dependency_order(roots, available, source):
    ordered = []
    active = set()

    def visit(name):
        if name in active:
            raise ValueError("cyclic local import: " + name)
        if name in ordered:
            return
        active.add(name)
        for line in source(name).decode("utf-8").splitlines():
            match = re.match(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(.+)$", line)
            if match:
                for other in match[1].split("--")[0].split():
                    if other in available:
                        visit(other)
        active.remove(name)
        ordered.append(name)

    for name in roots:
        visit(name)
    return ordered


def main():
    OUT.mkdir()
    build = Path(os.environ["RUNNER_TEMP"]) / "prime-half-replay"
    build.mkdir()
    copied = OUT / "sources"
    copied.mkdir()
    head = git(WORK, "rev-parse", "HEAD").decode().strip()
    assert head == os.environ["GITHUB_SHA"]
    request_raw = git(WORK, "show", "HEAD:" + REQUEST)
    request = json.loads(request_raw)
    (OUT / "request.json").write_bytes(request_raw)
    env = dict(os.environ)
    report = {"research": head, "run": os.environ["GITHUB_RUN_ID"], "passed": False,
              "root_closed": False, "sources": {}, "commands": []}

    def record():
        (OUT / "kernel.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def run(label, args, cwd):
        command = [str(a) for a in args]
        out = OUT / (label + ".stdout")
        err = OUT / (label + ".stderr")
        print("Running", label, flush=True)
        with out.open("wb") as stdout, err.open("wb") as stderr:
            result = subprocess.run(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
        report["commands"].append({"label": label, "argv": command, "cwd": str(cwd),
                                   "exit": result.returncode, "stdout": out.name, "stderr": err.name})
        record()
        if result.returncode:
            for path in (out, err):
                with path.open("rb") as stream:
                    stream.seek(max(0, path.stat().st_size - 12000))
                    print(stream.read().decode("utf-8", errors="replace"), flush=True)
            result.check_returncode()
        return out

    record()
    assert git(UPSTREAM, "rev-parse", "HEAD").decode().strip() == UPSTREAM_HEAD
    assert git(FORMAL, "rev-parse", "HEAD").decode().strip() == FORMAL_HEAD
    assert git(ROOT / "loader", "rev-parse", "HEAD").decode().strip() == LOADER_HEAD
    assert git(ROOT / "loader", "hash-object", LOADER).decode().strip() == LOADER_BLOB
    assert git(UPSTREAM, "rev-parse", "HEAD:" + R1).decode().strip() == R1_BLOB
    catalog = json.loads(git(UPSTREAM, "show", "HEAD:data/catalog.json"))
    assert catalog["meta"]["upstreamCommit"] == FORMAL_HEAD
    assert (FORMAL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    previous = json.loads(git(WORK, "show", "HEAD:" + PINS))
    manifest = json.loads(git(FORMAL, "show", "HEAD:lake-manifest.json"))
    packages = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    assert packages == previous["lake_packages"] and packages["mathlib"] == MATHLIB_HEAD
    report.update(upstream=UPSTREAM_HEAD, formal=FORMAL_HEAD, packages=packages, r1_git_blob=R1_BLOB)
    files = git(WORK, "ls-tree", "--name-only", "HEAD:lemmas").decode().splitlines()
    source_paths = {n[:-5]: "lemmas/" + n for n in files if n.endswith(".lean")}
    for module, (path, blob) in EXTRA.items():
        assert git(WORK, "rev-parse", "HEAD:" + path).decode().strip() == blob
        source_paths[module] = path
    contents = {}

    def source(name):
        if name not in contents:
            contents[name] = git(WORK, "show", "HEAD:" + source_paths[name])
        return contents[name]

    order = dependency_order(request["theorems"], source_paths, source)
    assert set(request["theorems"]) == set(request["sha256"]) and order
    for module in order:
        content = source(module)
        digest = sha256(content).hexdigest()
        for locked in (previous["sources_sha256"], request["sha256"]):
            if module in locked:
                assert digest == locked[module], "Source SHA-256 mismatch: " + module
        (build / (module + ".lean")).write_bytes(content)
        (copied / (module + ".lean")).write_bytes(content)
        report["sources"][module] = {"path": source_paths[module], "sha256": digest,
                                     "git_blob": git(WORK, "rev-parse", "HEAD:" + source_paths[module]).decode().strip()}
    r1_bytes = git(UPSTREAM, "show", "HEAD:" + R1)
    canonical = Path(*R1_MODULE.split(".")).with_suffix(".lean")
    (build / canonical).parent.mkdir()
    (build / canonical).write_bytes(r1_bytes)
    (copied / canonical.name).write_bytes(r1_bytes)
    report["module_order"] = order
    record()
    helpers = runpy.run_path(str(LOADER))
    helpers["TEMP"].mkdir(exist_ok=True)
    lean = helpers["toolchain"]()
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    version = run("version", [lean, "--version"], build).read_text(encoding="utf-8").strip()
    assert "version 4.33.1" in version and helpers["KERNEL"] in version
    report.update(lean=version, official_release=helpers["ASSET"])
    record()
    lake = lean.parent / "lake.exe"
    run("cache", [lake, "exe", "cache", "get"], FORMAL)
    for name, rev in packages.items():
        assert git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD").decode().strip() == rev
    run("formal", [lake, "build", "+FormalConjectures.ErdosProblems.«1052»:olean"], FORMAL)
    # Resolve Lake's path entries in its own working directory before running Lean elsewhere.
    path_probe = "import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p))"
    path = run("formal-path", [lake, "env", sys.executable, "-c", path_probe], FORMAL).read_text(encoding="utf-8").strip()
    assert path and all(Path(p).is_absolute() for p in path.split(os.pathsep))
    env["LEAN_PATH"] = str(build) + os.pathsep + path
    run("compile-R1", [lean, "-j1", "-o", canonical.with_suffix(".olean"), canonical], build)
    for name in order:
        run("compile-" + name, [lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"], build)
    for name in request["theorems"]:
        run("kernel-" + name, [lean.parent / "leanchecker.exe", "-v", name], build)
    names = [m + "." + n for m, ns in request["theorems"].items() for n in ns]
    audit = "".join("import " + m + "\n" for m in request["theorems"]) + "\n/-! Audit the prime-half descent and canonical unitary bridges. -/\n\n"
    audit += "".join("#print axioms " + n + "\n" for n in names)
    (build / "Audit.lean").write_text(audit, encoding="utf-8")
    (copied / "Audit.lean").write_text(audit, encoding="utf-8")
    output = run("axioms", [lean, "-j1", "-DwarningAsError=true", "Audit.lean"], build).read_text(encoding="utf-8")
    report["axioms"] = {name: helpers["axioms"](output, name) for name in names}
    report["passed"] = True
    record()


if __name__ == "__main__":
    main()
