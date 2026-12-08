"""Verify archived native sparse-half theorems against the original ten-class geometry."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
GEOMETRY = {"polytope.json": "fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07",
            "triangulation.json": "b7d693f549af159b46e2eb4ae6bacf15313b8cc4a99ef73f549b92baa0e8f149"}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def audit_root(archive, source, root, record, commands, simplex, vertices):
    name = f"Root{root}"
    decl = f"W160Ten{name}.sparse_root"
    assert record["ok"]
    proof = archive.read(f"sources/{name}.lean").decode()
    match = re.search(r"theorem sparse_root\s*:\s*(?:W160TenCover\.)?Good\s+([\w.]+)", proof)
    cell = match.group(1)
    declarations = proof if "." not in cell else archive.read(f"sources/W160C{root}Charts.lean").decode()
    pattern = r"def\s+" + cell.split(".")[-1] + r"\s*:\s*Array ℕ\s*:=\s*#\[([^\]]+)\]"
    coordinates = list(map(int, re.search(pattern, declarations).group(1).split(",")))
    expected = [sum((256 * n) << (14 * i) for i, n in enumerate(vertices[v])) for v in simplex]
    assert coordinates == expected
    compiled = commands[f"module-{name}"]
    fresh = commands[f"fresh-{name}"]
    def exit_code(cmd):
        return cmd.get("exit", cmd.get("exit_code"))
    assert exit_code(compiled) == exit_code(fresh) == 0
    ordinary = f"fresh-{name}.log" in archive.namelist()
    raw = archive.read(f"fresh-{name}." + ("log" if ordinary else "stdout"))
    assert digest(raw) == fresh["stdout_sha256"]
    if ordinary:
        assert digest(raw) == record["fresh_stdout_sha256"]
        claim = record
        report = raw.decode()
    else:
        assert len(record["declarations"]) == 1
        claim = record["declarations"][0]
        report = "\n".join(json.loads(line)["data"] for line in raw.splitlines() if line.strip())
    assert claim["declaration"] == decl and set(claim["axioms"]) <= ALLOWED
    assert decl in report and "W160TenCover.Good" in report
    actual_axioms = re.search(re.escape("'" + decl + "' depends on axioms:") + r"\s*\[([^\]]+)\]", report)
    assert actual_axioms and {a.strip() for a in actual_axioms.group(1).split(",")} == set(claim["axioms"])
    assert not re.search(r"\b(?:sorryAx|admit|sorry)\b", report)
    return {"root": root, "declaration": decl, "source_sha256": digest(proof.encode()),
            "cell": cell, "simplex_vertices": simplex, "ordered_packed_coordinates_matched": True,
            "artifact": source["id"], "run": source["run"], "compile": compiled, "fresh_import": fresh,
            "axioms": sorted(claim["axioms"]), "fresh_output": report.strip()}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    geometry = {}
    for name, expected_digest in GEOMETRY.items():
        data = (args.geometry / name).read_bytes()
        assert digest(data) == expected_digest
        geometry[name] = json.loads(data)
    assert digest(args.baseline.read_bytes()) == "772e391f3b85789579be09059433e431d8e23bfe4be42305fc2d40e973afc275"
    baseline = json.loads(args.baseline.read_bytes())
    known = set(baseline["completed_ids"])
    simplices = geometry["triangulation.json"]["simplices"]
    vertices = geometry["polytope.json"]["vertices"]
    assert len(known) == 970 and len(simplices) == 1006
    found = {}
    for source in json.loads(args.artifacts.read_bytes()):
        path = args.archives / f"{source['id']}.zip"
        assert digest(path.read_bytes()) == source["sha256"], path
        with ZipFile(path) as archive:
            verdict = json.loads(archive.read("verdict.json"))
            compiler = (archive.read("compiler.log").decode() if "compiler.log" in archive.namelist()
                        else verdict["compiler"])
            assert COMPILER in compiler and "4.33.1" in compiler
            sums = archive.read("SHA256SUMS").decode()
            for line in sums.splitlines():
                checksum, member = line.split("  ", 1)
                assert digest(archive.read(member)) == checksum, member
            commands = {c["label"]: c for c in json.loads(archive.read("commands.json"))}
            roots = verdict.get("roots", verdict.get("per_root"))
            for root, record in roots.items():
                idx = int(root)
                if idx in known:
                    continue
                assert idx not in found
                rec = audit_root(archive, source, idx, record, commands, simplices[idx], vertices)
                rec["job_verdict"] = verdict["verdict"]
                found[idx] = rec
    remaining = sorted(set(range(len(simplices))) - known - set(found))
    result = {"graph": 735071281600, "compiler_commit": COMPILER, "original_ledger_sha256":
              digest(args.baseline.read_bytes()), "geometry_sha256": GEOMETRY, "previous": len(known),
              "additional": sorted(found), "verified_individual_simplices": len(known) + len(found),
              "remaining": remaining, "total": len(simplices),
              "recovered_proofs": [found[k] for k in sorted(found)]}
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(f"{len(known)} original + {len(found)} recovered = {len(known)+len(found)}/{len(simplices)}")
    print("Remaining:", remaining)

if __name__ == "__main__":
    main()
