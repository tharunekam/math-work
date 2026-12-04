"""Check the final-module repair against the exact failed V11 input and compiler diagnostics."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
OLD=ROOT/"hosted-lean-bridges-v11"
OBS=ROOT/"bridge-observations/47307224294"
NAME="PatternNormalization35Review.lean"
RAW="de654b5e69df6bead5c979a0dbae24984c6cc3df2300f399a8534c3b8dedce69"
OLD_SHA="c34642267daa882a9d264d26de251a93a220d82d6046ceb4b0ae0bc021691d9f"
NEW_SHA="93baef25b12e1a6394864564018dc7a781a7f710bd9488738538f468bfc3161b"


def meta(f):
    data=f.read_bytes()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}


def read(f):return json.loads(f.read_bytes())


def check():
    before=OLD/"derived"/NAME
    after=HERE/NAME
    assert meta(before)=={"bytes":5550,"sha256":OLD_SHA} and meta(after)=={"bytes":5614,"sha256":NEW_SHA}
    old,new=before.read_text(),after.read_text()
    left="  · simp only [normalizeFamily, if_pos selected]\n    exact ⟨packing, rfl, rfl⟩"
    right="  · have unchanged : normalizeFamily i F = F := by\n      simp only [normalizeFamily, if_pos selected]\n    rw [unchanged]\n    exact ⟨packing, rfl, rfl⟩"
    assert old.count(left)==1 and len(re.findall(r"\bvariable\b",old))==4
    assert new==re.sub(r"\bvariable\b","flagId",old.replace(left,right,1))
    header=r"^theorem \w+.*? := by"
    assert re.findall(header,new,re.M|re.S)==re.findall(header,re.sub(r"\bvariable\b","flagId",old),re.M|re.S)
    axioms=re.findall(r"^#print axioms (\w+)",new,re.M)
    assert len(axioms)==8 and axioms==re.findall(r"^#print axioms (\w+)",old,re.M)
    raw,integ=read(OBS/"recovered/research-helper-receipt.json"),read(OBS/"artifact-integrity.json")
    assert meta(OBS/"recovered/research-helper-receipt.json")["sha256"]==integ["raw_receipt_sha256"]==RAW
    assert meta(OBS/"artifact-integrity.json")["sha256"]=="d69ee636c1558759b8b10e973a45d24655f89c2c6044443b95d6016739afbcc3"
    assert integ["integrity_passed"] and raw["helper_check_passed"] is False and raw["observed_axiom_report_count"]==183
    row=raw["compile_ledger"]["modules"][-1]
    assert row["source_sha256"]==OLD_SHA and row["exit_code"]==1 and row["stopped_for"] is None and row["elapsed_seconds"]==3.8034964679999916
    assert row["cgroup_memory_events_before"]==row["cgroup_memory_events_after"] and "oom_kill 0\n" in row["cgroup_memory_events_after"]
    err=row["compiler_errors"]
    assert [e["pos"]["line"] for e in err]==[51,86,86,87,97,97,97,110] and len(err)==8
    assert "but is expected to have type\n  True" in err[0]["data"] and "unexpected token 'variable'" in err[1]["data"] and "unexpected token 'variable'" in err[4]["data"]
    assert err[-1]["data"]=="Unknown constant `physical_normalization_clause`"
    return dict(status="STATIC_PASS",checks=["exact_selected_branch_and_four_identifier_replacements","eight_headers_modulo_bound_name",
                "imports_data_other_proofs_and_reports_unchanged","exact_genuine_V11_diagnostics_and_verified_artifact"],
                old_source=meta(before),repaired_source=meta(after),report_names=axioms,new_source_kernel_checked=False,full_191_accepted=False)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path)
    cli.add_argument("--check-manifest",action="store_true")
    a=cli.parse_args()
    result=check()
    if a.check_manifest:
        rows=read(HERE/"MANIFEST.json")["files"]
        assert {r["path"] for r in rows}|{"MANIFEST.json"}=={f.name for f in HERE.iterdir() if f.is_file()}
        assert all(meta(HERE/r["path"])=={k:r[k] for k in ("bytes","sha256")} for r in rows)
        result["manifest_checked"]=True
    out=json.dumps(result,indent=2)+"\n"
    if a.output:a.output.write_text(out)
    print(out,end="")
