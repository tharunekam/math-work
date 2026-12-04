"""Recheck a downloaded successful research artifact. No Lean execution is claimed here."""
import argparse
import hashlib
import json
import zipfile
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("artifact", type=Path)
p.add_argument("zip", type=Path)
p.add_argument("commit")
p.add_argument("expected_zip_sha256")
args = p.parse_args()
root = args.artifact
digest = lambda b: hashlib.sha256(b).hexdigest()
load = lambda n: json.loads((root / (n+".json")).read_bytes())
assert digest(args.zip.read_bytes()) == args.expected_zip_sha256
original = {str(f.relative_to(root)) for f in root.rglob("*") if f.is_file()}
with zipfile.ZipFile(args.zip) as z:
    members = [n for n in z.namelist() if not n.endswith("/")]
    assert len(members) == len(original) and set(members) == original
    assert all(z.read(n) == (root/n).read_bytes() for n in members)
entries = {}
for line in (root/"SHA256SUMS").read_text().splitlines():
    h, n = line.split(None, 1)
    n = n.removeprefix("*")
    assert n not in entries and digest((root/n).read_bytes()) == h
    entries[n] = h
assert set(entries) == original-{"SHA256SUMS"}
r, req, reports = load("result"), load("request"), load("axiom-reports")
assert r["evidence_commit"] == r["github_sha"] == args.commit
assert r["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert r["research_kernel_checked"] and r["canonical_target_type_guard"]
assert r["full_target_proved"] is False and r["official_oma_verdict"] is None
assert r["upstream_merged"] is False
assert load("compiler")["sha256"] == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
assert load("inputs-before") == load("inputs-after")
assert load("runtime-before") == load("runtime-after")
for mod in req["modules"]:
    assert digest((root/"sources"/mod["source_path"]).read_bytes()) == mod["sha256"]
for fn in root.glob("*.invocation.json"):
    invocation = json.loads(fn.read_bytes())
    assert invocation["exit_code"] == 0 and not invocation["timed_out"]
for fn in [f"module-{i}.invocation" for i in range(1, len(req["modules"])+1)] + ["axiom-audit.invocation"]:
    assert load(fn)["exit_code"] == 0
assert len(reports) == len(req["declarations"]) == len({row["nonce"] for row in reports})
assert len(reports) == len({row["name"] for row in reports})
assert r["checked_declarations"] == [row["name"] for row in reports]
for row, want in zip(reports, req["declarations"]):
    assert row["name"] == want["name"] and row["expected_type"] == want["expected_type"]
    assert row["type_guard_compiled"] and row["marker_line"] < row["report_line"]
    assert set(row["axioms"]) <= {"Classical.choice","Quot.sound","propext"}
assert sorted({a for row in reports for a in row["axioms"]}) == sorted(r["axiom_union"])
print(json.dumps(dict(original_files=len(original), manifest_entries_verified=len(entries),
                      zip_sha256=args.expected_zip_sha256, zip_bytes=args.zip.stat().st_size,
                      modules=len(req["modules"]), guarded_names=len(reports),
                      separate_nonces=len(reports), result=r, compiler=load("compiler"))))
