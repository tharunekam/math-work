"""Replay the W105 helpers against immutable source files and the pinned predicate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

PREFIX = "research/math-fleet/workers/w105"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
CANONICAL_PATH = "FormalConjectures/OEIS/308734.lean"
MODULES = [
    "primitive/SevenModEight", "threeadic/ThreeAdic", "threeadic/ThreeAdicAudit",
    "threeadic/ThreeAdicValuations", "threeadic/ThreeAdicValuationsAudit",
    "offset/lean/OffsetCertificate", "offset/lean/OffsetMaskTable",
    "offset/lean/OffsetCertificateAudit", "offset/lean/ConcreteOffset", "rotations/DyadicRows",
]


def read_at(repo, commit, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{commit}:{path}"])


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def run(command, cwd, env):
    start = time.monotonic()
    result = subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True)
    return {"command": command, "exit": result.returncode, "seconds": round(time.monotonic() - start, 3),
            "stdout": result.stdout, "stderr": result.stderr}


def replay(args):
    canonical = read_at(args.formal, FC, CANONICAL_PATH)
    definition = re.search(r"^def A \(n : ℕ\) : Prop :=\n[^\n]+", canonical.decode(),
                           re.MULTILINE).group(0)
    audit = f"""import SevenModEight
import ConcreteOffset

local notation "ℕ" => Nat

namespace OeisA308734
{definition}
end OeisA308734

example (n : Nat) : OeisA308734.A n = A308734Primitive.Represented n := rfl
theorem checkedWitness : OeisA308734.A A308734Concrete.witness :=
  A308734Concrete.concrete_offset_barrier.2.1
#print axioms checkedWitness
"""
    report = {"source_commit": args.source, "formal_conjectures_commit": FC,
              "canonical_path": CANONICAL_PATH, "canonical_source_sha256": digest(canonical),
              "predicate_audit_source": audit,
              "scope": "Supporting theorems and exact finite witness. The predicate audit uses the original definition extracted verbatim. The official root theorem is open.",
              "runs": []}
    bin_dir = Path(args.bin).resolve()
    with tempfile.TemporaryDirectory(dir=args.tmp) as temp:
        build = Path(temp).resolve()
        env = {**os.environ, "PATH": str(bin_dir) + os.pathsep + os.environ["PATH"],
               "LEAN_PATH": str(build)}
        report["lean_version"] = subprocess.check_output(["lean", "--version"], cwd=build, env=env,
                                                        text=True).strip()
        for module in MODULES + ["CanonicalPredicateAudit"]:
            name = Path(module).name
            raw = (audit.encode() if name == "CanonicalPredicateAudit" else
                   read_at(args.fleet, args.source, f"{PREFIX}/{module}.lean"))
            dest = build / (name + ".lean")
            dest.write_bytes(raw)
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b", raw.decode()):
                raise ValueError(f"unexpected placeholder or declaration in {name}")
            commands = [["lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                        ["leanchecker", name]]
            record = {"module": module, "source_sha256": digest(raw), "checks": []}
            report["runs"].append(record)
            for command in commands:
                print(f"[{name}] {' '.join(command)}", flush=True)
                check = run(command, build, env)
                record["checks"].append(check)
                Path(args.output).write_text(json.dumps(report, indent=2) + "\n")
                print(f"[{name}] exit {check['exit']} in {check['seconds']}s", flush=True)
                if check["exit"]:
                    raise RuntimeError(f"{name}: {check}")
    Path(args.output).write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("source", "fleet", "formal", "bin", "output"):
        parser.add_argument("--" + option, required=True)
    parser.add_argument("--tmp", help="parent for a fresh, temporary build directory")
    replay(parser.parse_args())
