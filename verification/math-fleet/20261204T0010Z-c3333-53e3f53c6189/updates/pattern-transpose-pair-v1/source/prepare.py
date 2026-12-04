"""Materialize the single-theorem repair and check every row of the frozen table."""
import argparse
import hashlib
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FULL = ROOT / "c3333-pattern-normalization-review-v7/PatternNormalization35Review.lean"
OLD_SLICE = ROOT / "c3333-pattern-post12-diagnostic-v1/PatternTransposeSliceReview.lean"
OLD_MODULE = "PatternTransposeSliceReview"
MODULE = "PatternTransposePairSliceReview"
FULL_HASH = "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
SLICE_HASH = "c1fcf43bfa5de58d359f69226133fa6f34b3b4238549093d189ae49d9b05676a"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    full, old = FULL.read_bytes(), OLD_SLICE.read_bytes()
    assert sha(full) == FULL_HASH and sha(old) == SLICE_HASH
    start = old.index(b"theorem pattern_transpose :")
    end = old.index(b"#check pattern_transpose\n") + len(b"#check pattern_transpose\n")
    original = old[start:end]
    fragment = (HERE / "adjacent.lean.fragment").read_bytes()
    assert full.count(original) == 1 and fragment.count(b"by decide +kernel") == 1
    repaired = full.replace(original,fragment)
    isolated = old.replace(original,fragment).replace(OLD_MODULE.encode(),MODULE.encode())
    def header(src):
        return re.findall(rb"^theorem \w+\s*.*? := by", src, re.M|re.S)
    assert header(full) == header(repaired) and len(header(full)) == 26
    assert re.findall(rb"^#print axioms .+$",full,re.M) == re.findall(rb"^#print axioms .+$",repaired,re.M)
    assert repaired[repaired.index(b"/-- A finite fact about these"):]==full[full.index(b"/-- A finite fact about these"):]
    assert b"hasMissing" not in fragment and b"pattern_no_fixed" not in fragment
    rows_block = full.split(b"def catalogRows :",1)[1].split(b"\n]",1)[0]
    rows = [tuple(map(int,m)) for m in re.findall(rb"\((\d+), (\d+), (\d+), (\d+)\)",rows_block)]
    assert len(rows) == 658 and len({r[0] for r in rows}) == 658
    table = full.split(b"def transposeRows :",1)[1].split(b"#[",1)[1].split(b"]",1)[0]
    assert list(map(int,re.findall(rb"\d+",table))) == [i^1 for i in range(658)]
    comparisons = 0
    for i in range(0,658,2):
        even,odd = rows[i],rows[i+1]
        for a,b in [(even,odd),(odd,even)]:
            targets = [divmod(n,64) for n in b[1:]]
            for code in a[1:]:
                x,y = divmod(code,64)
                assert (y,x) in targets, (i,code,b)
                comparisons += 1
    before = full.index(original)
    report = {"original_source_sha256":FULL_HASH,"original_failed_slice_sha256":SLICE_HASH,
              "original_source_replacement_bytes":[before,before+len(original)],
              "original_public_headers_preserved":26,"original_public_reports_preserved":26,
              "only_changed_public_body":"pattern_transpose","original_no_fixed_body_unchanged":True,
              "pairs_checked":329,"orientation_checks":658,"transposed_cell_memberships_checked":comparisons,
              "whole_catalogue_scans_in_repair":1,"closed_finite_proof":"pairsOK catalogRows.toList = true",
              "source_sha256":sha(repaired),"slice_sha256":sha(isolated),"fragment_sha256":sha(fragment),
              "lean_executed":False,"kernel_checked":False,"performance_measured":False}
    files = {"PatternNormalization35Review.lean":repaired, MODULE+".lean":isolated,
             "ROW-REPLAY.json":(json.dumps(report,indent=2)+"\n").encode()}
    for name,data in files.items():
        if args.write:
            (HERE/name).write_bytes(data)
        else:
            assert data == (HERE/name).read_bytes(), name
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
