"""Independent immutable-input gate for the original A325480 seed-25 replay.

This checks source identities and coverage only. It does not execute Lean or
claim a compiler/kernel verdict. Canonical ancestors must keep their full
original imports. Authorship remains with W9061626 and the original sources.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile

WORKER = "09832ac96c2a434832747c8c992aa26eee8cfcbe"
CANONICAL = "54ddab419029031c1de5c349ec2b936d735af00b"
MANIFEST = "3f3535a04d5eac1a5ba5bad7892cf12195b2eeeda50ce6c815500c4bf113849e"
ARCHIVE = "46f91d1fcd6c10d2225a4b6610907911ada68b4c93d75b55aa0534d511fd9922"
EXTRA = {
    "Owner36LookupBlocks": "ab19e61c8d00c4adaeb8b624b189dd225719a6181565e2f67985bab967bb00d2",
    "Owner36CofactorSound": "0b1d06ebcb4787f9c8c5a85e5162004cd1d4c1a0bc5feee5786f5ee5c016f01d",
    "Owner36CofactorPhase": "8a7213fb236a576ab74af41cda0efeded275b1c7856edfb015d45f5d6de0d052",
    "Owner36CofactorRows": "1946168def4a1f3dd8d807aa1b9c23c725c6c4a99146b961e01f784b127a9f28",
    "Owner36CofactorEvaluation": "ade067507724214d353be003cd9dfbdd5ebba37ae49deda27f68e1afff2f1789",
    "Owner36CofactorCertificates": "574ed027b11d5c4649c5796923265eff6874aa906f9fa9404f28ebc8b408df2d",
    "Owner36CofactorOracle": "7a7580c1ff22cf5938565fdada908c3f5bfa5eb072c4d88659f1ce4970aac5bc",
    "Owner36OrbitWords": "532c858d48e3908d394628bc5372869b08f052eb83bc176ceef155ff46017be0",
    "Owner36OrbitFold": "a1c4905fa6c6881b93b86fd04c60a946da95607f0ce7f1598221abbdf8a7d449",
}
PARENTS = {
    "statements/oeis-a325480.lean": ("bd87d536a30ab2b4b87cc6dd861db80986a8301c", "9b0a7953fd2605d21180524b7e48423015434534c2d2d2ddca7d9f4d6e113dbc"),
    "reductions/oeis-a325480.R1.lean": ("4cbf057059a6f2d5a3dbe92b688c61bfb37b3e8d", "fdfdb29b546e9c14371e03bb873677e738b2036bd33f9a607d04b7900dfc8bda"),
    "reductions/oeis-a325480.R1.H3.R2.lean": ("2bff8a28cb590e031ab430bd820a8417b4790112", "7ecedd6542f0694e15786bd70a5202dc3c244fd2165e2600cad363845f71f06b"),
    "reductions/oeis-a325480.R1.H3.R2.H3.R1.lean": ("4376db72da751ba00c011ce8fd40a835b8a4d086", "6f43f53edae2c43a39cf3892786c3e392c9d39d41cf0cdaa065354ed9fd3c05c"),
}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def git_blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def need(cond, message):
    if not cond:
        raise ValueError(message)


def audit_source(j):
    lines = [
        "import Owner36AdaptiveSeed25",
        "",
        "/-! Exact seed-25 interfaces, independently restated by session sess-20261211-2248-l8f5.",
        "No LookupSource instance or extra theorem premise is supplied in this audit.",
        "Original proof and certificate authorship remains W9061626. -/",
        "",
        "namespace Seed25L8f5Audit",
        "open A325480Modular.AnchorCertificate",
        "open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2",
        "",
    ]
    aliases = []
    for i, group in enumerate(j["groups"]):
        lo, hi = group["lo"], group["hi"]
        name = f"span_{i:02d}"
        aliases.append(name)
        lines += [f"theorem {name} : Covered 25 {lo} {hi} := adaptive_25_span_{lo}_{hi}",
                  f"#print axioms {name}", ""]
    expression = aliases[0]
    for name in aliases[1:]:
        expression = f"combineBlocks ({expression}) {name}"
    lines += [f"theorem all_offsets : Covered 25 0 71 := {expression}",
              "theorem exact_seed : A325480Modular.checkOwnerSeed 36 25 = true := seed_of all_offsets",
              "theorem original_assembly : A325480Modular.checkOwnerSeed 36 25 = true := checkedAdaptiveSeed25",
              "#print axioms all_offsets", "#print axioms exact_seed",
              "#print axioms original_assembly", "end Seed25L8f5Audit", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="Flat exact Lean sources and the original seed-25 manifest/archive")
    parser.add_argument("--canonical-root", type=Path, help="Original canonical statements/ and reductions/ directories")
    parser.add_argument("--write-audit", type=Path)
    args = parser.parse_args()
    base = args.inputs
    manifest_bytes = (base / "adaptive-seed-25.json").read_bytes()
    need(digest(manifest_bytes) == MANIFEST, "Original manifest identity differs")
    j = json.loads(manifest_bytes)
    archive_bytes = (base / "adaptive-seed-25.tar.gz").read_bytes()
    need(digest(archive_bytes) == ARCHIVE == j["archive_sha256"], "Original source archive identity differs")
    need(j["seed"] == 25 and j["nodes"] == 7784 and len(j["groups"]) == 23 and len(j["modules"]) == 47,
         "Original source dimensions differ")
    archived = {}
    with tarfile.open(base / "adaptive-seed-25.tar.gz", "r:gz") as tar:
        for m in tar:
            if m.isfile():
                name = Path(m.name).stem
                need(name not in archived, f"Duplicate archive module {name}")
                archived[name] = tar.extractfile(m).read()
    need(set(archived) == set(j["modules"]), "Original archive module inventory differs")
    expected = dict(j["modules"], **EXTRA)
    records = []
    for name, sha in expected.items():
        b = (base / (name + ".lean")).read_bytes()
        need(digest(b) == sha, f"Source digest differs for {name}")
        if name in archived:
            need(b == archived[name], f"Source bytes differ from original archive for {name}")
        need(not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", b), f"Forbidden token in {name}")
        records.append({"module": name, "bytes": len(b), "sha256": sha, "git_blob": git_blob(b)})
    intervals = []
    offsets = []
    for g in j["groups"]:
        source = (base / (g["result"] + ".lean")).read_text()
        spans = [tuple(map(int, pair)) for pair in re.findall(
            r"private theorem adaptive_25_\d+ : Covered 25 (\d+) (\d+) :=", source)]
        need(spans == [(n, n + 1) for n in range(g["lo"], g["hi"])], "Offset gap, overlap or wrong target")
        need(f"theorem adaptive_25_span_{g['lo']}_{g['hi']} : Covered 25 {g['lo']} {g['hi']}" in source,
             "Span conclusion differs")
        offsets += [a for a, _ in spans]
        intervals.append([g["lo"], g["hi"]])
    need(offsets == list(range(71)), "The 71 first-offset positions are not exactly covered")
    need(sum(g["nodes"] for g in j["groups"]) == 7784, "Tree node total differs")
    final = (base / "Owner36AdaptiveSeed25.lean").read_text()
    need("theorem checkedAdaptiveSeed25 : checkOwnerSeed 36 25 = true :=" in final, "Final seed type differs")
    parent_records = []
    if args.canonical_root:
        for path, (blob, sha) in PARENTS.items():
            b = (args.canonical_root / path).read_bytes()
            need(digest(b) == sha and git_blob(b) == blob, f"Canonical source identity differs for {path}")
            parent_records.append({"path": path, "bytes": len(b), "sha256": sha, "git_blob": blob})
    text = audit_source(j)
    if args.write_audit:
        args.write_audit.write_text(text)
    print(json.dumps({"status": "STATIC_INPUTS_MATCH", "worker_commit": WORKER, "canonical_commit": CANONICAL,
                      "source_archive_sha256": ARCHIVE, "source_manifest_sha256": MANIFEST,
                      "records": records, "canonical_records": parent_records,
                      "canonical_bytes_checked": bool(args.canonical_root), "offset_intervals": intervals,
                      "offset_count": len(offsets), "nodes": 7784,
                      "audit_source_sha256": digest(text.encode()), "lean_verdict": None}, indent=2))


if __name__ == "__main__":
    main()
