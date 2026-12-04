"""Verify the corrected private branch against the exact failed source and genuine error."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
OLD=ROOT/"c3333-pattern-adjacent-pair-fallback-v1"
OBS=ROOT/"bridge-observations/47304422226"
OLD_MF="7736722a147525e80b20e533e4eeb985529546fbf3b7aa969b7151cc606b5264"
FAILED="150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6"
SLICE="PatternTransposePairSliceReview.lean"
FULL="PatternNormalization35Review.lean"


def meta(p):
    b=p.read_bytes()
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}


def load(p):
    return json.loads(p.read_bytes())


def check():
    assert meta(OLD/"MANIFEST.json")["sha256"]==OLD_MF
    for row in load(OLD/"MANIFEST.json")["files"]:
        assert meta(OLD/row["path"])=={k:row[k] for k in ("bytes","sha256")}
    old=(OLD/"adjacent.lean.fragment").read_text()
    new=(HERE/"adjacent.lean.fragment").read_text()
    start=old.index("              simpa only [Nat.mul_succ] using ih rest bound tail")
    end=old.index("\n",start)+1
    replacement=new[start:len(new)-(len(old)-end)]
    assert replacement.startswith("              have even :") and replacement.count("List.getElem_cons_succ")==2
    assert replacement.endswith("              simpa only [takeEven, takeOdd] using ih rest bound tail\n")
    assert new==old[:start]+replacement+old[end:]
    for file,count in ((SLICE,1),(FULL,26)):
        a,b=(OLD/file).read_text(),(HERE/file).read_text()
        assert a.count(old)==1 and b==a.replace(old,new,1)
        assert re.findall(r"^theorem \w+.*? := by",a,re.M|re.S)==re.findall(r"^theorem \w+.*? := by",b,re.M|re.S)
        prints=re.findall(r"^#print axioms .+$",b,re.M)
        assert len(prints)==count and prints==re.findall(r"^#print axioms .+$",a,re.M)
    assert meta(HERE/SLICE)=={"bytes":5513,"sha256":"f5f1747b8314eef11d0ef964c3895b0656c3154ac4679f22ef944e87f38ecea1"}
    assert meta(HERE/FULL)=={"bytes":43953,"sha256":"8f147b0d4d837f4aff8799b794325ee59729f0a0352822edb9c6860d00dc506d"}
    receipt=OBS/"recovered/research-helper-receipt.json"
    raw,integ=load(receipt),load(OBS/"artifact-integrity.json")
    assert meta(receipt)["sha256"]==integ["raw_receipt_sha256"]==FAILED
    assert integ["integrity_passed"] and integ["zip_sha256"]=="18b020bb84031145e6acfc01bb1a1bfcbd5053395f733982c19e91dafa33fe2d"
    assert raw["helper_check_passed"] is False and raw["observed_axiom_report_count"]==68
    row=raw["compile_ledger"]["modules"][-1]
    assert row["source_sha256"]==meta(OLD/SLICE)["sha256"] and row["exit_code"]==1 and row["elapsed_seconds"]==5.604676583000014
    assert row["cgroup_memory_events_before"]==row["cgroup_memory_events_after"] and "oom_kill 0\n" in row["cgroup_memory_events_after"]
    err,=row["compiler_errors"]
    assert err["pos"]=={"line":62,"column":14} and "has type\n  adjacentSpec rest[2 * k] rest[2 * k + 1]" in err["data"]
    assert "adjacentSpec (a :: b :: rest)[2 * k + 2] (a :: b :: rest)[2 * k + 2 + 1]" in err["data"]
    return {"checks":["predecessor_manifest_and_every_file","one_private_branch_with_all_other_bytes_identical",
                      "one_isolated_and_26_original_headers_and_prints","real_failed_receipt_and_full_artifact_integrity",
                      "exact_single_induction_error_and_zero_OOM_events"],"status":"STATIC_PASS","slice":meta(HERE/SLICE),
            "full_candidate":meta(HERE/FULL),"kernel_checked":False,"performance_measured":False,"full_pattern_reports_credited":0}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path)
    cli.add_argument("--check-manifest",action="store_true")
    args=cli.parse_args()
    result=check()
    if args.check_manifest:
        listed=load(HERE/"MANIFEST.json")["files"]
        assert {x["path"] for x in listed}|{"MANIFEST.json"}=={f.name for f in HERE.iterdir() if f.is_file()}
        assert all(meta(HERE/x["path"])=={k:x[k] for k in ("bytes","sha256")} for x in listed)
        result["manifest_checked"]=True
    msg=json.dumps(result,indent=2)+"\n"
    if args.output:args.output.write_text(msg)
    print(msg,end="")
