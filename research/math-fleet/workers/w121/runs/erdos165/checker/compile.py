"""Compile an ordered set of W121 research modules against the pinned Formal Conjectures Ramsey definitions."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path.cwd()
BOARD = Path("research/math-fleet/workers/w121/runs/erdos165")
PACKET = ROOT / "harness" / BOARD / "checker"
FORMAL = ROOT / "formal"
RESULTS = ROOT / "results"
FORMAL_SHA = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def request():
    req = json.loads((PACKET / "request.json").read_text())
    require(re.fullmatch(r"[0-9a-f]{40}", req["source_commit"]), "invalid committed source ref")
    modules = req["modules"]
    require(isinstance(modules, list) and modules, "provide a nonempty ordered modules list")
    names = set()
    for m in modules:
        name = m["module"]
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", name), "invalid module name")
        require(name not in names, "duplicate module name")
        names.add(name)
        path = Path(m["path"])
        require(not path.is_absolute() and ".." not in path.parts and path.is_relative_to(BOARD)
                and path.suffix == ".lean", "expected a W121 H2 Lean source file")
        require(re.fullmatch(r"[a-f0-9]{64}", m["sha256"]), "invalid source digest")
    return req


def main():
    req = request()
    if sys.argv[1] == "request":
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("source_commit=" + req["source_commit"], file=out)
        return 0
    require(sys.argv[1] == "compile", "unknown operation")
    RESULTS.mkdir(exist_ok=True)
    receipt = {
        "purpose": "research module compilation",
        "request_sha": os.environ["GITHUB_SHA"], "source_commit": req["source_commit"],
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "formal_sha": FORMAL_SHA, "modules": [], "commands": [],
    }
    log = RESULTS / "compiler.log"

    def run(argv):
        print("$", *argv, flush=True)
        with log.open("ab") as file:
            file.write(("\n$ " + " ".join(map(str, argv)) + "\n").encode())
            file.flush()
            rc = subprocess.run(argv, cwd=FORMAL, stdout=file, stderr=subprocess.STDOUT).returncode
        receipt["commands"].append({"argv": list(map(str, argv)), "exit_code": rc})
        if rc:
            raise subprocess.CalledProcessError(rc, argv)

    def compile_source(name, data):
        path = Path(*name.split(".")).with_suffix(".lean")
        src = FORMAL / path
        out = FORMAL / ".lake/build/lib/lean" / path.with_suffix(".olean")
        require(not src.exists(), f"would overwrite existing source {path}")
        src.parent.mkdir(parents=True, exist_ok=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(data)
        run(["lake", "env", "lean", "-o", str(out.relative_to(FORMAL)), str(path)])

    rc = 1
    try:
        require(git("archive", "rev-parse", "HEAD") == req["source_commit"], "unexpected source commit")
        require(git(FORMAL, "rev-parse", "HEAD") == FORMAL_SHA, "unexpected FormalConjectures commit")
        require((FORMAL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "wrong toolchain")
        receipt["lean_version"] = subprocess.check_output(["lean", "--version"], text=True).strip()
        require("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean_version"], "wrong Lean build")
        run(["lake", "build", "FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey",
             "FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal"])
        for m in req["modules"]:
            # Git supplies the committed blob bytes, independent of working-tree filters.
            data = subprocess.check_output(["git", "-C", "archive", "show", "HEAD:" + m["path"]])
            require(sha256(data) == m["sha256"], "digest mismatch: " + m["path"])
            receipt["modules"].append(dict(m, bytes=len(data)))
            start = log.stat().st_size
            compile_source(m["module"], data)
            # Lean can compile declarations using sorryAx; a successful exit alone
            # is not a kernel-axiom audit. Check the exact printed declarations.
            output = log.read_bytes()[start:].decode("utf-8", errors="replace")
            names = re.findall(r"(?m)^#print axioms ([^\s]+)\s*$", data.decode("utf-8"))
            audit = {}
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            require("sorryAx" not in output and "declaration uses `sorry`" not in output,
                    "forbidden sorry in " + m["module"])
            for name in names:
                match = re.search(r"'" + re.escape(name) +
                                  r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
                require(match is not None, "missing axiom printout for " + name)
                axioms = {x.strip() for x in (match.group(1) or "").split(",") if x.strip()}
                require(axioms <= allowed, "forbidden axioms for " + name + ": " + str(sorted(axioms - allowed)))
                audit[name] = sorted(axioms)
            receipt["modules"][-1]["axiom_audit"] = audit
        rc = 0
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        rc = e.returncode if isinstance(e, subprocess.CalledProcessError) else 1
        with log.open("a") as file:
            print(str(e), file=file)
    finally:
        receipt["exit_code"] = rc
        receipt["compiler_log_sha256"] = sha256(log.read_bytes())
        (RESULTS / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(log.read_text(errors="replace")[-10000:], flush=True)
    return rc


if __name__ == "__main__":
    sys.exit(main())
