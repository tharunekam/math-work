from pathlib import Path
import json
import sys
d=Path(sys.argv[1]).resolve();raw=json.loads((d/'all-core-proofs.json').read_text());sel=[r for r in raw if r['hints']<=25];roots=[frozenset(map(int,x.split()[2:]))for x in (d/'roots.txt').read_text().splitlines()]
def lit(i):return f'({abs(i)-1},{"true" if i>0 else "false"})'
out=['''import SmallCoreLemmas
import RowAudit
namespace W40SmallCore
open W40PackedBoard W40SharedWorlds W40Joint W40Coloring W40Reflection W40PairData W40FullPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
structure Cert where
  lits : List Lit
  refutes : ∀ v : Nat → Bool, (∀ j, modelsClause v (read j)) → (∀ l ∈ lits, v l.1 = l.2) → False

def certs : Array Cert := #[
''']
w=[]
for r in sel:
 lits=','.join(lit(l) for l in r['cube'])
 args=' '.join(f'(hv {lit(l)} (by decide))' for l in r['cube'])
 w.append(f'  ⟨[{lits}],fun v hr hv => core{r["case"]} v hr {args}⟩')
out.append(',\n'.join(w)+']')
out+=['''
def within (i k : Nat) : Bool := match certs[k]? with
  | none => false
  | some c => c.lits.all fun l => (regionAt i).units.contains l

theorem covered {i k : Nat} (valid : within i k = true) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  let v := fun n => W40Rules.atomValue h (W40GuardedRows.decode n)
  have models : ∀ j, modelsClause v (read j) :=
    tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)
  have seen : holds v (regionAt i) := W40SharedGeometry.compatible (treeAt i) hp hq
  cases hc : certs[k]? with
  | none => simp [within,hc] at valid
  | some c =>
    have all : c.lits.all (fun l => (regionAt i).units.contains l) = true := by simpa [within,hc] using valid
    exact c.refutes v models (fun l hl => seen l (List.contains_iff_mem.mp (List.all_eq_true.mp all l hl)))

''']
pairs=[]
for idx,r in enumerate(roots):
 opts=[i for i,c in enumerate(sel)if set(c['cube'])<=r]
 if opts:pairs.append((idx,opts[0]))
assert len(pairs)==413
out.append('def witnesses : List (Nat × Nat) := ['+','.join(f'({i},{j})'for i,j in pairs)+']')
for j in range(0,len(pairs),25):
 out.append(f'def certPage{j//25} : PLift (((witnesses.drop {j}).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩')
out.append('def coverTable := witnesses.all (fun w => within w.1 w.2)')
out.append('private theorem appendTrue {xs ys : List (Nat × Nat)} (a : xs.all (fun w => within w.1 w.2) = true) (b : ys.all (fun w => within w.1 w.2) = true) : (xs++ys).all (fun w => within w.1 w.2) = true := by simp [List.all_append,a,b]')
term='rfl'
for j in reversed(range(0,len(pairs),25)):term=f'(appendTrue certPage{j//25}.down {term})'
out.append('theorem coverTable_true : coverTable = true := '+term)
out.append('''theorem selected {i k : Nat} (mem : (i,k) ∈ witnesses) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  covered (List.all_eq_true.mp coverTable_true (i,k) mem) hp hq
end W40SmallCore
#print axioms W40SmallCore.selected
''')
(d/'SmallCoreBinding.lean').write_text('\n'.join(out));print(len(pairs))
