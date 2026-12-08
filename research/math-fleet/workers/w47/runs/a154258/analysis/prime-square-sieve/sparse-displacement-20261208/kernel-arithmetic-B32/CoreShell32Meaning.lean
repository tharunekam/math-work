module
prelude
public import CoreShell32AllRec

@[expose] public section
namespace A154258.CoreShell32

def Fib (k : Nat) : Nat := (fibPair k).1

theorem lookup_pair (k : Nat) (hk : k < 701) : (f k, f (k+1)) = fibPair k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (by omega)
    have hl : f k = (fibPair k).1 := congrArg Prod.fst prev
    have hr : f (k+1) = (fibPair k).2 := congrArg Prod.snd prev
    have step : f (k+2) = f k + f (k+1) :=
      of_decide_eq_true (allRecurrences k (Nat.zero_le _) (by omega))
    change (f (k+1), f (k+2)) = ((fibPair k).2, (fibPair k).1 + (fibPair k).2)
    exact Prod.ext hr (by rw [step, hl, hr])

theorem lookup_fib (k : Nat) (hk : k < 702) : f k = Fib k := by
  cases k with
  | zero => rfl
  | succ k => exact congrArg Prod.snd (lookup_pair k (by omega))

theorem fib_le_next (k : Nat) : Fib k ≤ Fib (k+1) := by
  cases k with
  | zero => decide
  | succ n =>
    change (fibPair n).2 ≤ (fibPair n).1 + (fibPair n).2
    omega

theorem fib_mono {a b : Nat} (h : a ≤ b) : Fib a ≤ Fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_le_next _)

def Eligible (i j : Nat) : Prop :=
  1<i ∧ 1<j ∧ (Fib i%2=1 ∨ Fib j%2=1) ∧ Fib i + Fib j * Fib j ≤ 2*root

def Witness (i j : Nat) : Prop :=
  ∃ slot s t, slot<1433 ∧ p slot≠root*root ∧ 3≤p slot ∧ p slot%2=1 ∧
    1<s ∧ s<702 ∧ 1<t ∧ t<702 ∧ (Fib s%2=1 ∨ Fib t%2=1) ∧
    p slot+Fib s+Fib t*Fib t=root*root+Fib i+Fib j*Fib j

theorem eligible_bounds {i j : Nat} (h : Eligible i j) : i<355 ∧ j<179 := by
  obtain ⟨_, _, _, total⟩ := h
  have e := finite_edges
  rw [lookup_fib 355 (by decide), lookup_fib 179 (by decide)] at e
  constructor
  · apply Nat.lt_of_not_ge
    intro b
    have t := fib_mono b
    omega
  · apply Nat.lt_of_not_ge
    intro b
    have v := fib_mono b
    have prod := Nat.mul_le_mul v v
    omega

theorem witness_of_test {i j packed : Nat} (h : Eligible i j) (checked : test i j packed = true) :
    Witness i j := by
  obtain ⟨hi, hj⟩ := eligible_bounds h
  have fi := lookup_fib i (by omega)
  have fj := lookup_fib j (by omega)
  have gate : 1<i ∧ 1<j ∧ (f i%2=1 ∨ f j%2=1) ∧ f i+f j*f j≤2*root := by
    simpa only [Eligible, fi, fj] using h
  unfold test at checked
  rw [if_pos gate] at checked
  obtain ⟨slot, different, lower, odd, hs, hS, ht, hT, parity, equation⟩ :=
    of_decide_eq_true checked
  refine ⟨packed/(702*702), (packed/702)%702, packed%702, slot, different, lower, odd,
    hs, hS, ht, hT, ?_, ?_⟩
  · simpa only [lookup_fib _ hS, lookup_fib _ hT] using parity
  · simpa only [lookup_fib _ hS, lookup_fib _ hT, fi, fj] using equation

#print axioms lookup_fib
#print axioms eligible_bounds
#print axioms witness_of_test
end A154258.CoreShell32
