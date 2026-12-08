module

prelude
public import Init.Data.Array.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Omega
public import CoreShell32FibData00
public import CoreShell32FibData01
public import CoreShell32FibData02
public import CoreShell32FibData03
public import CoreShell32FibData04
public import CoreShell32FibData05
public import CoreShell32PrimeData00
public import CoreShell32PrimeData01
public import CoreShell32PrimeData02
public import CoreShell32PrimeData03
public import CoreShell32PrimeData04
public import CoreShell32PrimeData05
public import CoreShell32PrimeData06
public import CoreShell32PrimeData07
public import CoreShell32PrimeData08
public import CoreShell32PrimeData09
public import CoreShell32PrimeData10
public import CoreShell32PrimeData11

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.CoreShell32

def root : Nat := 27158347773698898730743856401549218265037892395524702826522872913109975041
def f (k : Nat) : Nat :=
  match k/32 with
  | 0 => (Chunks.fib00[k%32]?).getD 0
  | 1 => (Chunks.fib01[k%32]?).getD 0
  | 2 => (Chunks.fib02[k%32]?).getD 0
  | 3 => (Chunks.fib03[k%32]?).getD 0
  | 4 => (Chunks.fib04[k%32]?).getD 0
  | 5 => (Chunks.fib05[k%32]?).getD 0
  | 6 => (Chunks.fib06[k%32]?).getD 0
  | 7 => (Chunks.fib07[k%32]?).getD 0
  | 8 => (Chunks.fib08[k%32]?).getD 0
  | 9 => (Chunks.fib09[k%32]?).getD 0
  | 10 => (Chunks.fib10[k%32]?).getD 0
  | 11 => (Chunks.fib11[k%32]?).getD 0
  | 12 => (Chunks.fib12[k%32]?).getD 0
  | 13 => (Chunks.fib13[k%32]?).getD 0
  | 14 => (Chunks.fib14[k%32]?).getD 0
  | 15 => (Chunks.fib15[k%32]?).getD 0
  | 16 => (Chunks.fib16[k%32]?).getD 0
  | 17 => (Chunks.fib17[k%32]?).getD 0
  | 18 => (Chunks.fib18[k%32]?).getD 0
  | 19 => (Chunks.fib19[k%32]?).getD 0
  | 20 => (Chunks.fib20[k%32]?).getD 0
  | 21 => (Chunks.fib21[k%32]?).getD 0
  | _ => 0

def lookupPrime (k : Nat) : Nat :=
  match k/32 with
  | 0 => (Chunks.prime00[k%32]?).getD 2
  | 1 => (Chunks.prime01[k%32]?).getD 2
  | 2 => (Chunks.prime02[k%32]?).getD 2
  | 3 => (Chunks.prime03[k%32]?).getD 2
  | 4 => (Chunks.prime04[k%32]?).getD 2
  | 5 => (Chunks.prime05[k%32]?).getD 2
  | 6 => (Chunks.prime06[k%32]?).getD 2
  | 7 => (Chunks.prime07[k%32]?).getD 2
  | 8 => (Chunks.prime08[k%32]?).getD 2
  | 9 => (Chunks.prime09[k%32]?).getD 2
  | 10 => (Chunks.prime10[k%32]?).getD 2
  | 11 => (Chunks.prime11[k%32]?).getD 2
  | 12 => (Chunks.prime12[k%32]?).getD 2
  | 13 => (Chunks.prime13[k%32]?).getD 2
  | 14 => (Chunks.prime14[k%32]?).getD 2
  | 15 => (Chunks.prime15[k%32]?).getD 2
  | 16 => (Chunks.prime16[k%32]?).getD 2
  | 17 => (Chunks.prime17[k%32]?).getD 2
  | 18 => (Chunks.prime18[k%32]?).getD 2
  | 19 => (Chunks.prime19[k%32]?).getD 2
  | 20 => (Chunks.prime20[k%32]?).getD 2
  | 21 => (Chunks.prime21[k%32]?).getD 2
  | 22 => (Chunks.prime22[k%32]?).getD 2
  | 23 => (Chunks.prime23[k%32]?).getD 2
  | 24 => (Chunks.prime24[k%32]?).getD 2
  | 25 => (Chunks.prime25[k%32]?).getD 2
  | 26 => (Chunks.prime26[k%32]?).getD 2
  | 27 => (Chunks.prime27[k%32]?).getD 2
  | 28 => (Chunks.prime28[k%32]?).getD 2
  | 29 => (Chunks.prime29[k%32]?).getD 2
  | 30 => (Chunks.prime30[k%32]?).getD 2
  | 31 => (Chunks.prime31[k%32]?).getD 2
  | 32 => (Chunks.prime32[k%32]?).getD 2
  | 33 => (Chunks.prime33[k%32]?).getD 2
  | 34 => (Chunks.prime34[k%32]?).getD 2
  | 35 => (Chunks.prime35[k%32]?).getD 2
  | 36 => (Chunks.prime36[k%32]?).getD 2
  | 37 => (Chunks.prime37[k%32]?).getD 2
  | 38 => (Chunks.prime38[k%32]?).getD 2
  | 39 => (Chunks.prime39[k%32]?).getD 2
  | 40 => (Chunks.prime40[k%32]?).getD 2
  | 41 => (Chunks.prime41[k%32]?).getD 2
  | 42 => (Chunks.prime42[k%32]?).getD 2
  | 43 => (Chunks.prime43[k%32]?).getD 2
  | 44 => (Chunks.prime44[k%32]?).getD 2
  | _ => 2

def p (k : Nat) : Nat := lookupPrime (k%1433)

def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | k+1 => let pair := fibPair k; (pair.2, pair.1+pair.2)

theorem recurrence : (List.range 700).all (fun k => decide (f (k+2) = f k + f (k+1))) = true := by
  rfl

theorem table_matches_recurrence (k : Nat) (hk : k+1 < 702) :
    fibPair k = (f k, f (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := ih (by omega)
    have next : f (k+2) = f k + f (k+1) :=
      of_decide_eq_true (List.all_eq_true.mp recurrence k (List.mem_range.mpr (by omega)))
    change ((fibPair k).2,(fibPair k).1+(fibPair k).2) = (f (k+1), f (k+2))
    rw [old, next]

theorem finite_edges :
    2*root < f 355 ∧ 2*root < f 179 * f 179 := by decide +kernel

def test (i j packed : Nat) : Bool :=
  let s := (packed/702)%702
  let t := packed%702
  let slot := packed/(702*702)
  let fi := f i
  let fj := f j
  let fs := f s
  let ft := f t
  let residual := p slot
  if 1<i ∧ 1<j ∧ (fi%2=1 ∨ fj%2=1) ∧ fi+fj*fj≤2*root then
    decide (slot<1433 ∧ residual≠root*root ∧ 3≤residual ∧ residual%2=1 ∧
      1<s ∧ s<702 ∧ 1<t ∧ t<702 ∧ (fs%2=1 ∨ ft%2=1) ∧
      residual+fs+ft*ft=root*root+fi+fj*fj)
  else true

#print axioms table_matches_recurrence
#print axioms finite_edges

end A154258.CoreShell32
