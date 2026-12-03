"""Independent exact-artifact review. No SAT solver is started."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import numpy as np

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "totalizer_model.py"
source_bytes = SOURCE.read_bytes()
ns = {"__file__":str(SOURCE), "__name__":"reviewed_totalizer_snapshot"}
exec(compile(source_bytes, str(SOURCE), "exec"), ns)
Totalizer = ns["Totalizer"]


def merge_profiles():
    total = 0
    by_lengths = []
    for an in range(1, 17):
        for bn in range(1, 17):
            cs = []
            encoder = Totalizer(an+bn, cs, cap=16)
            av = list(range(1, an+1))
            bv = list(range(an+1, an+bn+1))
            cv = encoder.merge(av, bv)
            ac = np.arange(an+1)[:,None,None]
            bc = np.arange(bn+1)[None,:,None]
            cc = np.arange(len(cv)+1)[None,None,:]
            shape = (an+1, bn+1, len(cv)+1)
            sat = np.ones(shape, dtype=bool)
            def value(literal):
                variable = abs(literal)
                if variable <= an:
                    v = ac >= variable
                elif variable <= an+bn:
                    v = bc >= variable-an
                else:
                    v = cc >= variable-an-bn
                return v if literal > 0 else ~v
            for clause in cs:
                present = np.zeros(shape, dtype=bool)
                for literal in clause:
                    present |= value(literal)
                sat &= present
            expected = cc == np.minimum(ac+bc,16)
            assert np.array_equal(sat, expected), (an,bn)
            checked = (an+1)*(bn+1)*(len(cv)+1)
            by_lengths.append(dict(left=an,right=bn,output=len(cv),profiles=checked))
            total += checked
    # Explicitly include underlying child counts above the truncation limit.
    cs = []
    encoder = Totalizer(32, cs, cap=16)
    encoder.merge(list(range(1,17)), list(range(17,33)))
    ac = np.arange(65)[:,None]
    bc = np.arange(65)[None,:]
    cc = np.minimum(ac+bc,16)
    for clause in cs:
        present = np.zeros((65,65), dtype=bool)
        for literal in clause:
            variable = abs(literal)
            v = ac >= variable if variable<=16 else bc >= variable-16 if variable<=32 else cc >= variable-32
            present |= v if literal>0 else ~v
        assert present.all()
    return dict(cap=16, child_length_pairs=256, monotone_profile_assignments=total,
                explicit_actual_child_counts=4225, actual_child_count_range=[0,64],
                includes_saturated_children=True, by_child_lengths=by_lengths)


def main():
    checks = merge_profiles()
    tiles, hv, num, clauses, flags, representatives, quadrant_bits = ns["build"]()
    metadata = json.loads((ROOT.parent / "totalizer-results" / "input.json").read_text())
    assert not metadata["incremental"], "This review targets the ordinary input."
    h = hashlib.sha256()
    h.update(f"p cnf {num} {len(clauses)}\n".encode())
    for clause in clauses:
        h.update((" ".join(map(str,clause))+" 0\n").encode())
    actual = hashlib.sha256(Path(metadata["input"]).read_bytes()).hexdigest()
    assert h.hexdigest() == actual == metadata["input_sha256"]
    patterns = ns["m"].patterns()
    assert len(patterns) == 662 and len({tuple(p) for p in patterns}) == 662
    assert all(p == sorted(p) and len(p) in (2,3) and len(set(p))==len(p) for p in patterns)
    assert all(0<=n//64<17 and 0<=n%64<17 for p in patterns for n in p)
    lookup = {tuple(p):i for i,p in enumerate(patterns)}
    for p in patterns:
        transpose=tuple(sorted(64*(v%64)+v//64 for v in p))
        assert transpose in lookup and transpose != tuple(p)
    result = dict(
        reviewed_utc=datetime.now(timezone.utc).isoformat(),
        reviewer="/root/prize_scout", source=str(SOURCE),
        source_sha256=hashlib.sha256(source_bytes).hexdigest(),
        input=str(metadata["input"]), input_sha256=actual,
        exact_model_regeneration_matches=True,
        variables=num, clauses=len(clauses), placements=len(tiles),
        hole_variables=len(hv), catalogs=len(flags), patterns_per_catalog=list(map(len,flags)),
        representative_selector_count=len(representatives),
        merge_checks=checks,
        manual_review={
            "truncated_backward_clauses":"PASS: omitted threshold beyond cap cannot occur because i+j+1<=cap.",
            "short_child_overflow":"PASS: a child shorter than cap represents its full leaf count.",
            "exact_pattern_logic":"PASS: distinct positive holes plus upper count of pattern size fix exactly that set.",
            "conditional_support":"PASS: with>=4 holes the clause is satisfied; below4 the selected exact pattern contains every hole.",
            "global_partition":"PASS: four quadrants and cross are disjoint and cover the board.",
            "rotation_transpose":"PASS as satisfiability normalization; not asserted as a symmetry of each packing.",
            "catalog_provenance":"Requires separately checked exhaustive at-most3 catalog; positive controls alone are insufficient."},
        verdict="PASS: no unsound strengthening found in this exact artifact.",
        limitations="Manual mathematical review and finite encoder checks; no new SAT run, UNSAT proof, Lean check, or full problem solution.")
    dest = ROOT / "totalizer-review.json"
    dest.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k != "merge_checks"},indent=2))
    print(json.dumps({k:v for k,v in checks.items() if k!="by_child_lengths"},indent=2))


if __name__ == "__main__":
    main()
