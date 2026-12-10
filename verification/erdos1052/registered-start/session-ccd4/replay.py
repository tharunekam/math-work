"""Strictly compile and independently replay the owned initial-state repair."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

MODULES = ["WitegFiniteAbundance", "TagCancellation", "WitegRefinedTagMass",
           "WitegSixSlabFloor", "WitegResidualDonors", "WitegLeastDonor",
           "WitegAllocatedMass", "OrdinaryProduct", "WitegTerminalCoverage",
           "WitegStripSupport", "WitegOrdinaryCapacity", "WitegDonorFilter",
           "WitegPrimeFilter", "WitegSaturatedLedger", "RegisteredBridge",
           "WitegRegisteredStart"]
EXPECTED = "a60038efb4d5b3830b4c9cc253bd4e6269d1562f2b4cdaac36ffa42bfcdac6f4"
ORIGINAL = "f371fa4ed8feea9b429555ae350a7f569f2f0531cb239898925fe47974feed9c"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
THEOREM = "WitegRegisteredStart.initial_state"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def utc():
    return datetime.now(timezone.utc).isoformat()

def digest(data):
    return sha256(data).hexdigest()

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", required=True, type=Path)
    parser.add_argument("--formal", required=True, type=Path)
    parser.add_argument("--result", required=True, type=Path)
    args = parser.parse_args()
    candidate, formal, out = args.candidate.resolve(), args.formal.resolve(), args.result.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "sources").mkdir(exist_ok=True)
    here = Path(__file__).resolve().parent
    original = (here / "original-WitegRegisteredStart.lean").read_bytes()
    repaired = (candidate / "lemmas/WitegRegisteredStart.lean").read_bytes()
    assert digest(original) == ORIGINAL
    assert digest(repaired) == EXPECTED
    def statement(data):
        return data.split(b"theorem initial_state", 1)[1].split(b" := by", 1)[0]
    assert statement(original) == statement(repaired), "initial_state signature changed"
    assert git(candidate, "hash-object", "lemmas/WitegRegisteredStart.lean") == "a65cc05dbfa12512e6a66ff37c9c9033453b9730"
    assert git(candidate, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "candidate differs from triggering commit"
    version = subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip()
    assert LEAN in version, version
    assert git(formal, "rev-parse", "HEAD") == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") == "0df444a360eaa60ab8c11dca51a86af692955474"
    report = {"session": "sess-20261210-0109-ccd4", "started_at": utc(),
              "candidate": git(candidate, "rev-parse", "HEAD"),
              "formal": git(formal, "rev-parse", "HEAD"),
              "mathlib": git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD"),
              "compiler": version, "original_sha256": ORIGINAL,
              "repaired_sha256": EXPECTED, "exact_signature_preserved": True,
              "theorem": THEOREM, "modules": [], "commands": [], "accepted": False}
    receipt = out / "initial-state-receipt.json"
    def save():
        receipt.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    def run(command, label):
        start, clock = utc(), time.monotonic()
        result = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        (out / (label + ".stdout")).write_bytes(result.stdout)
        (out / (label + ".stderr")).write_bytes(result.stderr)
        item = {"label": label, "command": command, "cwd": str(formal), "started_at": start,
                "ended_at": utc(), "elapsed_seconds": time.monotonic() - clock,
                "exit": result.returncode, "stdout_sha256": digest(result.stdout),
                "stderr_sha256": digest(result.stderr)}
        report["commands"].append(item)
        save()
        print("CCD4_COMMAND " + json.dumps(item), flush=True)
        if result.returncode:
            print(result.stdout.decode("utf-8", errors="replace"), flush=True)
            print(result.stderr.decode("utf-8", errors="replace"), flush=True)
            raise RuntimeError(label + " exited " + str(result.returncode))
        return result.stdout + b"\n" + result.stderr
    save()
    for module in MODULES:
        data = (candidate / "lemmas" / (module + ".lean")).read_bytes()
        (out / "sources" / (module + ".lean")).write_bytes(data)
        (formal / (module + ".lean")).write_bytes(data)
        obj = ".lake/build/lib/lean/" + module + ".olean"
        output = run(["lake", "env", "lean", "-j1", "-DElab.async=false",
                      "-DwarningAsError=true", "-o", obj, module + ".lean"], module + ".compile")
        run(["lake", "env", "leanchecker", "-v", module], module + ".kernel")
        report["modules"].append({"name": module, "source_sha256": digest(data),
                                  "source_git_blob": git(candidate, "hash-object", "lemmas/" + module + ".lean"),
                                  "object_sha256": digest((formal / obj).read_bytes())})
        if module == "WitegRegisteredStart":
            matches = re.findall(r"'WitegRegisteredStart\.initial_state' depends on axioms:\s*\[([^\]]*)\]",
                                 output.decode("utf-8"), re.S)
            assert len(matches) == 1, "expected one exact named axiom audit"
            axioms = {a.strip() for a in matches[0].split(",") if a.strip()}
            assert axioms <= ALLOWED, axioms
            report["axioms"] = sorted(axioms)
            print("CCD4_INITIAL_STATE_AXIOMS " + json.dumps(report["axioms"]), flush=True)
        save()
    assert len(report["commands"]) == 32 and all(c["exit"] == 0 for c in report["commands"])
    assert len(report["modules"]) == 16 and "axioms" in report
    report["accepted"] = True
    report["completed_at"] = utc()
    save()
    print("CCD4_INITIAL_STATE_ACCEPTED " + json.dumps(report), flush=True)

if __name__ == "__main__":
    main()
