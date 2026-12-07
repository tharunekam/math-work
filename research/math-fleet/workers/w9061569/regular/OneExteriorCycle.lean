import Mathlib.Tactic

namespace Erdos552

/-- A vanishing sum of signed units has even length. The form below
is the parity identity used before imposing a vanishing sum. -/
theorem signed_unit_sum_parity {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    ∃ k : ℤ, (∑ i ∈ s, f i) = (s.card : ℤ) + 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih (by
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    rcases hf a (Finset.mem_insert_self a s) with hp | hm
    · exact ⟨k, by omega⟩
    · exact ⟨k-1, by omega⟩

/-- The odd-order arithmetic of a one-exterior-neighbor odd C4 family.
D is the common cycle degree and H the hub degree. -/
theorem one_exterior_odd_order_rigidity (N D H d : ℤ)
    (hD : 3 ≤ D) (hpar : D = 2*d+1)
    (hN : N = H*(D-1)+1)
    (hrow : N = D^2-2*D+H+3) :
    N = 11 ∧ D = 3 ∧ H = 5 := by
  have hp : (H-D)*(D-2) = 2 := by
    nlinarith only [hN,hrow]
  have hdpos : 0 < D-2 := by omega
  have he : 0 < H-D := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg hn hdpos.le
    nlinarith only [hp,hneg]
  have hnn : 0 ≤ (H-D-1)*(D-2) :=
    mul_nonneg (by omega) (by omega)
  have hle : D-2 ≤ 2 := by nlinarith only [hp,hnn]
  have hd3 : D = 3 := by omega
  have hh5 : H = 5 := by
    rw [hd3] at hp
    norm_num at hp
    omega
  have hn11 : N = 11 := by
    rw [hd3,hh5] at hN
    norm_num at hN
    exact hN
  exact ⟨hn11,hd3,hh5⟩

/-- The even-order arithmetic of a one-exterior-neighbor odd C4 family.
K is twice the number of hub pairs, F one plus twice the group size,
and h the degree of the hub-pair quotient. The last inequality is
the two-step bound on that quotient, whose codegrees are at most two. -/
theorem one_exterior_even_order_rigidity
    (N D H K F h d s : ℤ)
    (hD : 3 ≤ D) (hH : 0 ≤ H) (hh : 0 ≤ h)
    (hDpar : D = 2*d+1) (hHpar : H = 2*s)
    (hK : K = D-1+h) (hF : F = H+1-h)
    (hN : N = K*F)
    (hrow : N = D^2-2*D+H+3)
    (hcap : h*(h-1) ≤ K-2) :
    N = 10 ∧ D = 3 ∧ H = 4 ∧ h = 0 := by
  have hprod : K*F = D^2-2*D+H+3 := hN.symm.trans hrow
  have hs : K+F = D+H := by omega
  have hdisc : (K-F)^2+7 = (H-D+1)*(H+3*D-5) := by
    calc
      (K-F)^2+7 = (K+F)^2-4*(K*F)+7 := by ring
      _ = (H-D+1)*(H+3*D-5) := by rw [hs,hprod]; ring
  have hp : 0 < (H-D+1)*(H+3*D-5) := by
    rw [← hdisc]
    positivity
  have hsecond : 0 < H+3*D-5 := by omega
  have hfirst : 0 < H-D+1 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hsecond.le)) hp
  have he : 1 ≤ H-D := by omega
  have hfac : (K-1)*(F-1) = D^2-3*D+4 := by
    calc
      (K-1)*(F-1) = K*F-(K+F)+1 := by ring
      _ = D^2-3*D+4 := by rw [hprod,hs]; ring
  have heq : h^2-2*h = (H-D)*(D-2+h)+D-4 := by
    rw [hK,hF] at hfac
    nlinarith only [hfac]
  have hupper : h^2-2*h ≤ D-3 := by
    rw [hK] at hcap
    nlinarith only [hcap]
  have hmul : (H-D)*(D-2+h) ≤ 1 := by
    nlinarith only [heq,hupper]
  have hlower : D-2+h ≤ (H-D)*(D-2+h) := by
    have hn : 0 ≤ (H-D-1)*(D-2+h) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hn]
  have hd3 : D=3 := by omega
  have hh0 : h=0 := by omega
  have hh4 : H=4 := by
    rw [hd3,hh0] at heq
    norm_num at heq
    omega
  have hn10 : N=10 := by
    rw [hd3,hh4] at hrow
    norm_num at hrow
    exact hrow
  exact ⟨hn10,hd3,hh4,hh0⟩

end Erdos552

#print axioms Erdos552.signed_unit_sum_parity
#print axioms Erdos552.one_exterior_odd_order_rigidity
#print axioms Erdos552.one_exterior_even_order_rigidity
