"""Generate kernel-reduced blocks for the exhaustive four-site base case."""
from pathlib import Path
import itertools, struct, sys
p=Path(__file__).resolve().parent
out=Path(sys.argv[1]); rows=int(sys.argv[2]) if len(sys.argv)>2 else 4096
block=int(sys.argv[3]) if len(sys.argv)>3 else 16
assert rows%block==0 and rows//block&((rows//block)-1)==0
codes=[]
for line in (p/'models.tsv').read_text().splitlines():
    ident,kind,n,c=line.split()
    if n!='4':break
    assert int(ident)==len(codes)
    codes.append(sum(int(v)*4**i for i,v in enumerate(c)))
words=struct.unpack('<4096Q',(p/'witnesses-4.bin').read_bytes())
head='''module
public import CoverageCore
public section
namespace Erdos132.Coverage.Base
open Erdos132.Coverage
'''
body=[head,'@[expose] def model (i : Fin 22) : Nat :=','  match i.val with']
for i,c in enumerate(codes[:-1]):body.append(f'  | {i} => {c}')
body+= [f'  | _ => {codes[-1]}', '''
@[expose] def selected (w : Nat) : Fin 22 := ⟨(w % 65536) % 22, Nat.mod_lt _ (by decide)⟩

@[expose] def Match (row : Nat) : Prop := ∃ i : Fin 22, ∃ w : Nat, Valid 4 4 (by decide) (model i) row w

@[expose] def run (start : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => decide (Valid 4 4 (by decide) (model (selected w)) start w) && run (start+1) ws

theorem sound (ws : List Nat) (start : Nat) (h : run start ws = true) :
    ∀ i, i < ws.length → Match (start+i) := by
  induction ws generalizing start with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons w ws ih =>
    have parts := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => exact ⟨selected w, w, of_decide_eq_true parts.1⟩
    | succ j =>
      have t := ih (start+1) parts.2 j (Nat.lt_of_succ_lt_succ hi)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using t

@[expose] def Range (start size : Nat) := ∀ i, i < size → Match (start+i)

theorem join {a n m : Nat} (h₁ : Range a n) (h₂ : Range (a+n) m) : Range a (n+m) := by
  intro i hi
  by_cases small : i < n
  · exact h₁ i small
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    have t := h₂ j (Nat.lt_of_add_lt_add_left hi)
    simpa only [Nat.add_assoc] using t
''']
for start in range(0,rows,block):
 vals=', '.join(map(str,words[start:start+block])); body += [f'theorem range_{block}_{start} : Range {start} {block} :=',f'  sound [{vals}] {start} (by decide)']
size=block*2
while size<=rows:
 for start in range(0,rows,size):
  body+=[f'theorem range_{size}_{start} : Range {start} {size} :=',f'  join range_{size//2}_{start} range_{size//2}_{start+size//2}']
 size*=2
body+=['',f'theorem covered : ∀ i : Fin {rows}, Match i.val := by', '  intro i', f'  simpa only [Nat.zero_add] using range_{rows}_0 i.val i.isLt', '#print axioms covered','','end Erdos132.Coverage.Base']
out.write_text('\n'.join(body)+'\n')
