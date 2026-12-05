"""Generate a single core-only proof for the temporal period-seven obstruction."""
from pathlib import Path

header = r'''import Init

namespace Rule30Seven

/-- First time is the least-significant bit. The left column is the low word. -/
def start : Nat := 4590
def left (s : Nat) : Nat :=
  let b := s % 128
  let c := s / 128
  let tb := (b >>> 1) ||| ((b % 2) <<< 6)
  (tb ^^^ (b ||| c)) ||| (b <<< 7)

def go : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => left (go n s)

theorem go_add (a b s : Nat) : go (a+b) s = go b (go a s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change left (go (a+b) s) = left (go b (go a s))
    rw [ih]

theorem enters_cycle : go 21 start = go 6 start ∧ go 15 start ≠ start := by decide

theorem no_return (n : Nat) (hn : 0<n) : go n start ≠ start := by
  intro h
  have hm (m : Nat) : go (m*n) start = start := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.succ_mul, go_add, ih, h]
  have shifted := congrArg (go (6*n-6)) enters_cycle.1
  rw [←go_add, ←go_add] at shifted
  have indexA : 21+(6*n-6)=6*n+15 := by omega
  have indexB : 6+(6*n-6)=6*n := by omega
  rw [indexA, indexB, go_add, hm 6] at shifted
  exact enters_cycle.2 shifted

def batch (base : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (go 17 (base+n) ≠ start) && batch base n

def Region (lo hi : Nat) : Prop := ∀ s, lo≤s → s<hi → go 17 s ≠ start

theorem through_batch {lo n : Nat} (h : batch lo n = true) : Region lo (lo+n) := by
  induction n with
  | zero =>
    intro s h0 h1
    omega
  | succ n ih =>
    simp only [batch, Bool.and_eq_true, decide_eq_true_eq] at h
    intro s h0 h1
    by_cases he : s=lo+n
    · rw [he]
      exact h.1
    · exact ih h.2 s h0 (by omega)

theorem combine {a b c : Nat} (h : Region a b) (g : Region b c) : Region a c := by
  intro s hs ht
  by_cases hb : s<b
  · exact h s hs hb
  · exact g s (by omega) ht
'''
out=[header]
nodes=[]
stride=32
for i in range(16384//stride):
    n=f'case{i}'
    lo=stride*i
    out.extend(['set_option maxRecDepth 8192 in','set_option maxHeartbeats 8000000 in',
                f'private theorem {n} : Region {lo} {lo+stride} := through_batch (lo:={lo}) (n:={stride}) (by decide)'])
    nodes.append((lo,lo+stride,n))
level=0
while len(nodes)>1:
    smaller=[]
    for i,((lo,_,a),(_,hi,b)) in enumerate(zip(nodes[::2],nodes[1::2])):
        name=f'level{level}_{i}'
        out.append(f'private theorem {name} : Region {lo} {hi} := combine {a} {b}')
        smaller.append((lo,hi,name))
    nodes=smaller
    level+=1
out.extend([f'theorem no_seventeen : Region 0 16384 := {nodes[0][2]}',r'''
/-- Adjacent seven-bit column pairs encode as (left word) + 128*(right word).
A sequence of nineteen such temporal columns cannot begin with start. -/
theorem nineteen_impossible (pair : Nat → Nat) (valid : pair 17<16384)
    (update : ∀ j, j<17 → left (pair (j+1))=pair j) : pair 0 ≠ start := by
  have reach (j : Nat) (hj : j≤17) : go j (pair j) = pair 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show j+1=1+j by omega, go_add]
      change go j (left (pair (1+j))) = pair 0
      rw [show 1+j=j+1 by omega, update j (by omega)]
      exact ih (by omega)
  intro h
  have e := reach 17 (by decide)
  rw [h] at e
  exact no_seventeen (pair 17) (Nat.zero_le _) valid e

end Rule30Seven
#print axioms Rule30Seven.enters_cycle
#print axioms Rule30Seven.no_return
#print axioms Rule30Seven.no_seventeen
#print axioms Rule30Seven.nineteen_impossible
'''])
Path('SevenRight.lean').write_text('\n'.join(out)+'\n')
