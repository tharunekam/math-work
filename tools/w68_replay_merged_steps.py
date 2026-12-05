"""Prepare a pinned replay and verify each official reduction-step verdict."""
import json
from pathlib import Path
import re
import sys


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def prepare(manifest, tsv_path, github_output):
    upstream = manifest["upstream"]
    expect(re.fullmatch(r"[0-9a-f]{40}", upstream), "invalid canonical commit")
    proofs = manifest["proofs"]
    expect(proofs and len({p["pr"] for p in proofs}) == len(proofs), "empty or repeated PR")
    sparse = {"/tools/", "/data/"}
    with tsv_path.open("w") as rows:
        for proof in proofs:
            number, identifier = proof["pr"], proof["id"]
            expect(isinstance(number, int) and number > 0, "invalid PR number")
            expect(re.fullmatch(r"[A-Za-z0-9_.-]+\.R[1-9]\d*\.H[1-9]\d*", identifier),
                   f"invalid registered step: {identifier}")
            for key, length in (("head", 40), ("blob", 40), ("prerequisite_blob", 40), ("sha256", 64)):
                expect(re.fullmatch("[0-9a-f]{" + str(length) + "}", proof[key]), f"invalid {key}")
            expect(set(proof["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                   f"unexpected axiom in original verdict: {number}")
            print(number, identifier, proof["head"], proof["blob"], proof["sha256"],
                  proof["prerequisite_blob"], proof["target"], sep="\t", file=rows)
            sparse.add(f"/proofs/{identifier}.lean")
            parent = identifier.rsplit(".", 1)[0]
            while True:
                sparse.add(f"/reductions/{parent}.lean")
                ancestor = re.sub(r"\.H[1-9]\d*\.R[1-9]\d*$", "", parent)
                if ancestor == parent:
                    sparse.add(f"/statements/{parent.rsplit('.R', 1)[0]}.lean")
                    break
                parent = ancestor
    with github_output.open("a") as output:
        print(f"canonical={upstream}", "sparse<<END_SPARSE", *sorted(sparse), "END_SPARSE",
              sep="\n", file=output)


def verify(manifest, number, verdict_path):
    proof = next(p for p in manifest["proofs"] if p["pr"] == number)
    identifier = proof["id"]
    parent = identifier.rsplit(".", 1)[0]
    module = "R_" + re.sub(r"[^A-Za-z0-9_]", "_", parent)
    expected = {
        "file": f"proofs/{identifier}.lean", "problem": identifier, "type": "step",
        "prerequisite": f"reductions/{parent}.lean", "imports": f"OMAReductions.{module}",
        "target": proof["target"], "kind": proof["kind"], "polarity": "proof",
        "theorem": "OMA.solution", "ok": True, "errors": [], "verdict": "accepted",
    }
    verdict = json.loads(verdict_path.read_text())
    for key, value in expected.items():
        expect(verdict.get(key) == value, f"{key}: expected {value!r}, got {verdict.get(key)!r}")
    audit = re.search(r"^OMA_AUDIT_[0-9a-f]+\n'OMA\.solution' "
                      r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*\Z",
                      verdict["log"], re.MULTILINE)
    expect(audit, "missing final nonce-bound axiom audit")
    axioms = sorted(v.strip() for v in (audit.group(1) or "").split(",") if v.strip())
    expect(axioms == sorted(proof["axioms"]), f"axioms changed: {axioms}")
    print(json.dumps({"pr": number, "target": proof["target"], "axioms": axioms}))


if __name__ == "__main__":
    action, manifest_path, arg1, arg2 = sys.argv[1:]
    document = json.loads(Path(manifest_path).read_text())
    if action == "prepare":
        prepare(document, Path(arg1), Path(arg2))
    elif action == "verify":
        verify(document, int(arg1), Path(arg2))
    else:
        raise SystemExit(f"unknown replay action: {action}")
