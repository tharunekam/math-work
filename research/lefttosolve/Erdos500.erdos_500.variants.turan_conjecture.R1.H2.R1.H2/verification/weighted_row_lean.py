"""Rebuild W390BoundaryProfiles.lean and W390WeightedBoundary.lean from the nine-vertex witness.

Run from any directory. By default, imports use this verification directory and the two
Lean files are written beside the other research modules in the parent directory.
"""
import argparse
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output-dir', type=Path, default=HERE.parent)
parser.add_argument('--reference-dir', type=Path, default=HERE,
                    help='Directory containing the independent anchored_obstruction.py witness')
args = parser.parse_args()
output_dir = args.output_dir.resolve()
output_dir.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(args.reference_dir.resolve()))
from anchored_obstruction import EDGES, ALLOWED

WEIGHTS=(564,1081,1081,690,237,237,395,120,288)
CAP=122974560
HEAVY=range(4,9); PAIRS=list(combinations(HEAVY,2)); Q=list(combinations(HEAVY,3))
ROWS=[]
for a in range(4):
    row=[]
    for m in range(1024):
        def at(p):return (m>>PAIRS.index(p))&1
        if not all(sum(at(p) for p in combinations(q,2)) + int(q in EDGES) in ALLOWED for q in Q):continue
        cost=sum(WEIGHTS[a]*WEIGHTS[i]*WEIGHTS[j] for (i,j) in PAIRS if at((i,j)) != ((a,i,j) in EDGES))
        if cost<CAP: row.append((m,cost))
    ROWS.append(row)
SURV=[tuple(v for v,_ in r) for r in product(*ROWS) if sum(w for _,w in r)<CAP]
assert [len(r) for r in ROWS]==[4,2,4,3] and len(SURV)==12

def numerals(t):return ' '.join(map(str,t))
def name(t):return ''.join(map(str,t))
def mask_cond(idx,m):return f'bit m.val {idx}'

rows=['''import W390BoundaryRows

/-! The finite light rows with cost strictly less than the candidate minimum. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev AllowedCount (n : ℕ) := n ≠ 1 ∧ n ≠ 4

/-- For a fixed light vertex, its ten four-sets obtained using three heavy vertices. -/
abbrev RowLegal (m : Fin 1024) :=''']
for j,q in enumerate(Q):
    idx=[PAIRS.index(p) for p in combinations(q,2)];sm=' + '.join([*(f'bit m.val {i}' for i in idx),str(int(q in EDGES))]);rows.append('  AllowedCount ('+sm+')'+(' ∧' if j+1<len(Q) else ''))
rows+=['','theorem clean_row (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))', '    (fixed : HeavyFixed H) (a : Fin 4) : RowLegal (rowMask (W390FaceLaw.bit H) a) := by','  let e := W390FaceLaw.bit H', '  have row (i : ℕ) (hi : i < 10) : bit (rowMask (W390FaceLaw.bit H) a).val i =', '      (e (light a) (pairAt ⟨i, hi⟩).1 (pairAt ⟨i, hi⟩).2 : ℕ) := row_bit _ a ⟨i, hi⟩', '  refine ⟨'+', '.join('?_ ' for q in Q).replace(' ,',',').strip()+'⟩']
for q in Q:
    nums=numerals(q);b=int(q in EDGES);idx=[PAIRS.index(p) for p in combinations(q,2)];
    rows.extend([f'  · have h : (e {nums} : ℕ) = {b} :=',f'      (heavy_bit H fixed {nums} (by decide) (by decide)).trans (by decide +kernel)',f'    have k := law (light a) {nums}',f'    change AllowedCount ('+' + '.join([*(f'(e (light a) {numerals(p)} : ℕ)' for p in combinations(q,2)),f'(e {nums} : ℕ)'])+') at k', '    rw [h] at k', '    rw ['+', '.join(f'row {i} (by decide)' for i in idx)+']','    exact k'])
for a,row in enumerate(ROWS):
    rows+=['',f'abbrev Allowed{a} (m : Fin 1024) := '+' ∨ '.join(f'm = {m}' for m,_ in row),f'theorem row_options_{a} : ∀ m : Fin 1024, RowLegal m → rowCost {a} m < {CAP} → Allowed{a} m := by', '  decide +kernel']
rows+=['','/-- The twelve and only subthreshold combinations of the four affordable clean rows. -/','abbrev ShortProfile (a b c d : Fin 1024) :=']
for i,q in enumerate(SURV):rows.append('  ('+' ∧ '.join(f'{k} = {v}' for k,v in zip('abcd',q))+')'+(' ∨' if i+1<len(SURV) else ''))
rows+=['','theorem short_profile {a b c d : Fin 1024} (ha : Allowed0 a) (hb : Allowed1 b)', '    (hc : Allowed2 c) (hd : Allowed3 d)',f'    (cheap : rowCost 0 a + rowCost 1 b + rowCost 2 c + rowCost 3 d < {CAP}) : ShortProfile a b c d := by']
for i,arg in enumerate(['ha','hb','hc','hd']):rows.append(('  ' if i==0 else '    ')+f'rcases {arg} with '+' | '.join('rfl' for _ in ROWS[i])+(' <;>' if i<3 else ''))
rows+=['  all_goals revert cheap','  all_goals decide +kernel','','end W390WeightedBoundary','']
(output_dir/'W390BoundaryProfiles.lean').write_text('\n'.join(rows).replace('?_ ,','?_,').replace('?_ ⟩','?_⟩'))
out=['''import W390BoundaryProfiles
import W390BoundaryNoExtension

/-! Exact lower bound for the weighted one-light/two-heavy edits. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

/-- Any clean uniform three-graph agreeing with the witness on all-heavy triples pays at
least this much on its changed one-light/two-heavy triples. -/
theorem minimum_boundary_cost (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H) :
    122974560 ≤ ∑ t ∈ boundaryEdits H, boundaryWeight t := by
  classical
  rw [cost_eq_rows H hH]
  by_contra! tooCheap
  let e := W390FaceLaw.bit H
  let m := rowMask e
  have law : W390LinkVC.CleanLaw e := W390FaceLaw.law_of_clean_samples H hH Finset.univ
    ((W390Clone.cleanOn_univ_iff H hH).2 hc) (fun i : Vertex => i) Finset.mem_univ
  have small : rowCost 0 (m 0) + rowCost 1 (m 1) + rowCost 2 (m 2) + rowCost 3 (m 3) < 122974560 := by
    simpa only [Fin.sum_univ_four] using tooCheap
  have options := short_profile''']
for a in range(4):out.append(f'    (row_options_{a} (m {a}) (clean_row H law fixed {a}) (by omega))')
out+=['    small','  rcases options with '+' | '.join('h' for _ in SURV)]
for i,_ in enumerate(SURV):out.append(f'  · exact excluded_{i} H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2')
out+=['','end W390WeightedBoundary',''];(output_dir/'W390WeightedBoundary.lean').write_text('\n'.join(out))
print(json.dumps({'masks':SURV,'row_counts':list(map(len,ROWS)),'among_affordable':96,'strictly_below':len(SURV)}))
