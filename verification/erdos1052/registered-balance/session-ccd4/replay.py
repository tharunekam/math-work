"""Strictly compile and independently replay the owned balance repair."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

MODULES = ["WitegFraction","WitegFractionProof","WitegBalance","WitegBalanceRoot","WitegBalanceLower","WitegFiniteAbundance","WitegTagConsume","WitegChoiceCoverage","WitegChildState","WitegBalancedChild","OrdinaryProduct","RegisteredBridge","WitegRegisteredBalance"]
EXPECTED_AXIOMS = {"WitegBalance":["WitegBalance.initial","WitegBalance.selected_ratio","WitegBalance.advance"],"WitegBalanceRoot":["WitegBalance.initial_of_unitary_kernel"],"WitegBalanceLower":["WitegBalance.below_target","WitegBalance.kernel_strict"],"WitegBalancedChild":["WitegBalancedChild.exists_child"],"WitegRegisteredBalance":["WitegRegisteredBalance.from_registered"]}
EXPECTED = "e894fd69d432fc74c3b739994c500b886e8de931af0a74088363f74464c1ac7f"
ORIGINAL = "2cc240dabeb9efcdeaa2bd7d01efc7280cad301724e3c87819409d6107790f46"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
THEOREM = "WitegRegisteredBalance.from_registered"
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
    original = (here / "original-WitegRegisteredBalance.lean").read_bytes()
    repaired = (candidate / "lemmas/WitegRegisteredBalance.lean").read_bytes()
    assert digest(original) == ORIGINAL
    assert digest(repaired) == EXPECTED
    def statement(data):
        return data.split(b"theorem from_registered", 1)[1].split(b" := by", 1)[0]
    assert statement(original) == statement(repaired), "from_registered signature changed"
    assert git(candidate, "hash-object", "lemmas/WitegRegisteredBalance.lean") == "c6ac6554e2e0fe73520998f54e6bd7bde7a14ed9"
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
              "theorem": THEOREM, "modules": [], "commands": [], "axioms": {}, "accepted": False}
    receipt = out / "balance-receipt.json"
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
        for name in EXPECTED_AXIOMS.get(module, []):
            pattern = "'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
            matches = list(re.finditer(pattern, output.decode("utf-8"), re.S))
            assert len(matches) == 1, (name, "expected one exact named axiom audit")
            axioms = {a.strip() for a in (matches[0][1] or "").split(",") if a.strip()}
            assert axioms <= ALLOWED, (name, axioms)
            report["axioms"][name] = sorted(axioms)
            print("CCD4_BALANCE_AXIOMS " + json.dumps({name: sorted(axioms)}), flush=True)
        save()
    assert len(report["commands"]) == 26 and all(c["exit"] == 0 for c in report["commands"])
    assert len(report["modules"]) == 13 and set(report["axioms"]) == {n for names in EXPECTED_AXIOMS.values() for n in names}
    report["accepted"] = True
    report["completed_at"] = utc()
    save()
    print("CCD4_BALANCE_ACCEPTED " + json.dumps(report), flush=True)

if __name__ == "__main__":
    main()
