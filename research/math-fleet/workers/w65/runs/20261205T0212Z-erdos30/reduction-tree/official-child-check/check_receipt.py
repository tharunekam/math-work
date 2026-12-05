"""Validate the archived direct Lean replay. GitHub supplies overall CI status separately."""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from zipfile import BadZipFile, ZipFile

PINNED = {
    "formal-conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "upstream-oma": "3c469c620002173fb87c6c514c6507730c412786",
}
VERSION = ("Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "
           "819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)")
ROOT = "Erdos30.erdos_30.R3"
CHILD = ROOT + ".H1.R1"
NAMESPACE = "OMA.R_Erdos30_erdos_30_R3_H1_R1"
TARGET = NAMESPACE + ".H1"
BLOBS = {
    "reductions/" + ROOT + ".lean": "527027c56b65e8a934c968e9a5db5846ef609e62",
    "reductions/" + CHILD + ".lean": "2d7f393e641b44735b8258a93aaa66902ffc1d67",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
}
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
GATE = "step disproof submissions are not enabled yet; file a false-step review report"
PROOF_PATH = "proofs/" + CHILD + ".H1.lean"
AUDIT_SOURCE = ("import Evidence\n"
                "/-! Type and axiom audit for the exact-doubling reduction hypothesis. -/\n"
                "example : ¬ (" + TARGET + ") := OMA.disproof\n"
                "#print axioms OMA.disproof\n")
INPUTS = {
    "R3": "OMAReductions/R_Erdos30_erdos_30_R3",
    "R3Child": "OMAReductions/R_Erdos30_erdos_30_R3_H1_R1",
    "Evidence": "Evidence",
    "EvidenceAudit": "EvidenceAudit",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate field: {key}")
        result[key] = value
    return result


def check(archive_path, research, proof_path):
    require(re.fullmatch(r"[0-9a-f]{40}", research), "invalid expected research SHA")
    proof = proof_path.read_bytes()
    proof_hash = hashlib.sha256(proof).hexdigest()
    with ZipFile(archive_path) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "duplicate ZIP member")
        require(z.testzip() is None, "ZIP CRC failure")

        def read(name):
            return z.read(name).decode("utf-8")

        revs = unique(line.split("=", 1) for line in read("revisions.txt").splitlines())
        require(revs == {"research": research, **PINNED}, "revision mismatch")
        require(read("lean-version.txt").strip() == VERSION, "wrong Lean version")
        require(read("proof.sha256").split() == [proof_hash, PROOF_PATH], "proof SHA-256/path mismatch")
        require(read("EvidenceAudit.lean") == AUDIT_SOURCE, "audit source is not the pinned H1 type check")
        lint = json.loads(read("lint.json"), object_pairs_hook=unique)
        required = {"file": PROOF_PATH, "type": "step", "problem": CHILD + ".H1", "polarity": "disproof",
                    "theorem": "OMA.disproof", "target": TARGET,
                    "imports": "OMAReductions.R_Erdos30_erdos_30_R3_H1_R1",
                    "errors": [GATE]}
        require(lint.get("ok") is False and all(lint.get(k) == v for k, v in required.items()),
                "lint result is not the exact H1 negation with only the known submission gate")
        require(len(re.findall(r"^theorem\s+OMA\.disproof\s*:\s*¬\s*\(\s*" +
                               re.escape(TARGET) + r"\s*\)\s*:=", proof.decode(), re.M)) == 1,
                "proof does not declare the expected H1 negation")

        checks = unique((path, digest) for digest, path in
                        (line.split() for line in read("source-checks.txt").splitlines()))
        require(checks == BLOBS, "source Git blob manifest mismatch")

        commands, warnings = {}, {}
        for module, stem in INPUTS.items():
            output_option = "" if module == "EvidenceAudit" else f"-o .lake/build/lib/lean/{stem}.olean "
            expected_command = f"lake env lean --json -DautoImplicit=false {output_option}{stem}.lean"
            command = read(module + ".command").strip()
            require(command == expected_command, f"wrong compiler command for {module}")
            require(read(module + ".exit").strip() == "0", f"{module} exited nonzero")
            require(z.read(module + ".stderr") == b"", f"{module} emitted stderr")
            messages = [json.loads(line, object_pairs_hook=unique)
                        for line in read(module + ".jsonl").splitlines() if line.strip()]
            for msg in messages:
                allowed = {"information", "warning"} if module in {"R3", "R3Child"} else {"information"}
                require(msg.get("severity") in allowed, f"diagnostic from {module}: {msg}")
            warnings[module] = [msg["data"] for msg in messages if msg["severity"] == "warning"]
            if module == "EvidenceAudit":
                pattern = r"'OMA\.disproof' depends on axioms:\s*\[([^\]]*)\]"
                reports = [re.fullmatch(pattern, msg["data"].strip(), re.S) for msg in messages]
                reports = [match for match in reports if match]
                require(len(messages) == len(reports) == 1, "expected only one OMA.disproof axiom report")
                ax = [v.strip() for v in reports[0][1].split(",")]
                require(len(ax) == 3 and set(ax) == APPROVED, f"wrong OMA.disproof axioms: {ax}")
            commands[module] = command

    return {"research": research, "upstream": PINNED["upstream-oma"], "target": TARGET,
            "proof_sha256": proof_hash, "archive_sha256": hashlib.sha256(archive_path.read_bytes()).hexdigest(),
            "upstream_blobs": BLOBS, "commands": commands, "warnings": warnings, "axioms": sorted(APPROVED),
            "scope": "Direct Lean evidence for the disabled upstream step-disproof submission type"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("research")
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    try:
        receipt = check(args.archive, args.research, args.proof)
    except (OSError, ValueError, KeyError, TypeError, IndexError, BadZipFile) as exc:
        sys.exit(f"Receipt verification failed: {exc}")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
