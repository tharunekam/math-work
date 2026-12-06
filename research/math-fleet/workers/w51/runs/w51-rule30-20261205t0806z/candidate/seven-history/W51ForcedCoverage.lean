import W51ForcedCover
import W51IsolatedDriver

/-! Turning an arithmetic progression certificate into a finite-time
witness for Hee-San's canonical R2 isolated-driver law. The driver
may have several black phases. A future witness is obtained from
any one of them. -/
namespace W51.ForcedCoverage
open W51.ForcedHalf W51.ForcedPacked W51.ForcedCover

private theorem iterate_phase {w : Nat → Bool} {p : Nat}
    (period : ∀ t, w (t+p)=w t) (a k : Nat) : w (a+k*p)=w a := by
  induction k with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]

private theorem white_model {w X} (ex : Evolves w X) (n h : Nat)
    (initial : ∀ j, X 0 j=n.testBit j)
    (masked : ∀ t, t<h → w t=true → X t 0=true) (t : Nat) (early : t≤h) :
    ∀ j, X t j=cells (fun _ => false) n t j := by
  have ey := physical (fun _ => false) n
  induction t with
  | zero => exact initial
  | succ t ih =>
    have prev := ih (by omega)
    have forget : (X t 0 || w t)=(X t 0 || false) := by
      cases on : w t with
      | false => rfl
      | true => rw [masked t (by omega) on]
    intro j
    cases j with
    | zero => rw [ex.1,ey.1,forget,prev 0,prev 1]
    | succ j => rw [ex.2,ey.2,prev j,prev (j+1),prev (j+2)]

/-- A certificate for the initial word proves a witness before its
horizon under every isolated driver of period from 2 through 32. -/
theorem driver_witness {w X} (ex : Evolves w X) (p n h : Nat)
    (two : 2≤p) (maxPeriod : p≤32) (period : ∀ t, w (t+p)=w t)
    (black : ∃ t, w t=true) (isolated : ∀ t, w t=true → w (t+1)=false)
    (initial : ∀ j, X 0 j=n.testBit j) (cert : accepts n h=true) :
    ∃ t, t<h ∧ w t=true ∧ X t 0=w (t+1) := by
  classical
  apply Classical.byContradiction
  intro no
  have masked (t : Nat) (early : t<h) (on : w t=true) : X t 0=true := by
    cases state : X t 0 with
    | true => rfl
    | false => exact False.elim (no ⟨t,early,on,state.trans (isolated t on).symm⟩)
  obtain ⟨a,on⟩ := black
  have small := Nat.mod_lt a (by omega : 0<p)
  have phase := iterate_phase period (a%p) (a/p)
  have total : a%p+(a/p)*p=a := by rw [Nat.mul_comm (a/p) p]; exact Nat.mod_add_div a p
  rw [total,on] at phase
  obtain ⟨k,_,early,off⟩ := sound cert (a%p) p (by omega) two maxPeriod
  have again := (iterate_phase period (a%p) k).trans phase.symm
  have yes := masked (a%p+k*p) early again
  have same := white_model ex n h initial masked (a%p+k*p) (by omega) 0
  rw [yes,off] at same
  exact Bool.noConfusion same

/-- The full finite implication includes every western initial row
supported below 12 and every isolated nonempty driver with p≤32,
including nonprimitive periods. The 4,096-word certificate is
explicitly required. -/
theorem bounded_canonical
    (ground : ∀ i : Fin 4096, accepts i.val 450=true)
    (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat) (positive : 0<p) (maxPeriod : p≤32)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (isolated : ∀ t, w t=true → w (t+1)=false) (finite : ∀ j, 12≤j → X 0 j=false)
    (boundary : ∀ t, X (t+1) 0=xor (X t 1) (X t 0 || w t))
    (interior : ∀ t j, X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) :
    ∃ t, t<450 ∧ w t=true ∧ X t 0=w (t+1) := by
  let n := W51.SevenHistory.pack (X 0) 12 0
  have size : n<4096 := W51.SevenHistory.packed_bound _ _ _
  have initial (j : Nat) : X 0 j=n.testBit j := by
    by_cases low : j<12
    · have value := W51.SevenHistory.packed_value (X 0) 12 0 j low
      simpa only [n,Nat.zero_add] using value.symm
    · rw [finite j (by omega)]
      apply Eq.symm
      apply Nat.testBit_lt_two_pow
      have bound : n<2^12 := size
      exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_of_le (by decide) (by omega))
  have two : 2≤p := by
    apply Decidable.by_contra
    intro short
    obtain ⟨a,on⟩ := black
    have one : p=1 := by omega
    have q := period a
    rw [one,isolated a on,on] at q
    contradiction
  exact driver_witness ⟨boundary,interior⟩ p n 450 two maxPeriod period black isolated initial
    (ground ⟨n,size⟩)

#print axioms driver_witness
#print axioms bounded_canonical
end W51.ForcedCoverage
