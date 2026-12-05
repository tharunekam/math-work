"""Assemble the canonical single-mismatch proof from exactly the 476 independently authenticated ordinary imports."""
from pathlib import Path
import sys,json
directory=Path(sys.argv[1])
params=json.loads(Path(__file__).with_name('placements.json').read_text())
assert len(params)==476
mods=[f'GapCase{i:03d}' for i in range(476)]
for m in mods: assert (directory/(m+'.olean')).is_file(),m
for batch,start in enumerate(range(0,476,28)):
  part=list(range(start,min(start+28,476)))
  lines=['import SingleRoster',*['import '+mods[i] for i in part],'','namespace Green17Mirror280.Single', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0']
  names=[]
  for i in part[::2]:
    r=params[i];other=params[i+1];assert r['h']==other['h'] and r['blue']==other['blue'] and not r['redLeft'] and other['redLeft']
    mask=sum(1<<j for j in r['blue'])
    names.append(f"({r['h']},{mask})")
  lines.extend(['theorem block'+str(batch)+' : All ['+','.join(names)+'] := by','  exact ⟨'+','.join(f'⟨C{i}.checked,C{i+1}.checked⟩' for i in part[::2])+',True.intro⟩','end Green17Mirror280.Single'])
  (directory/f'GapBlock{batch:02d}.lean').write_text('\n'.join(lines)+'\n')
lines=['import Pure280Joined','import TwoMismatchPairs',*['import GapBlock'+str(i).zfill(2) for i in range(17)],'','namespace Green17Mirror280.Single','set_option maxRecDepth 100000','set_option maxHeartbeats 0',"private theorem merge {xs ys : List (Nat × Nat)} (x : All xs) (y : All ys) : All (xs++ys) := by","  induction xs with","  | nil => exact y","  | cons a tail ih => exact ⟨x.1,ih x.2⟩",'theorem all_checked : All keys := by']
proof='block16'
for i in reversed(range(16)): proof='merge block'+str(i)+' ('+proof+')'
lines.append('  exact '+proof)
lines.extend("""theorem original_two_mismatch_pairs (r : Fin 278 → Bool)
    (red : Green17Dyadic.RedFree r) (blue : Green17Dyadic.BlueFree r)
    (bad : ¬Green17Dyadic.Conclusion r) :
    ∃ p q : Fin 139, p≠q ∧ mismatch r p ∧ mismatch r q :=
  two_mismatch_pairs Green17Mirror280.pure_refuted all_checked r red blue bad

theorem original_h4_iff_two : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔
    ∀ r : Fin 278 → Bool, Green17Dyadic.RedFree r → Green17Dyadic.BlueFree r →
      16≤(Green17Dyadic.redPoints r).card → (Green17Dyadic.redPoints r).card≤140 →
      r 277=false → r 276=false →
      (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
      (∃ p q : Fin 139, p≠q ∧ mismatch r p ∧ mismatch r q) → Green17Dyadic.Conclusion r :=
  canonical_iff_two Green17Mirror280.pure_refuted all_checked
#print axioms all_checked
#print axioms original_two_mismatch_pairs
#print axioms original_h4_iff_two
end Green17Mirror280.Single""".splitlines())
(directory/'CompleteOneMismatch.lean').write_text('\n'.join(lines)+'\n')
