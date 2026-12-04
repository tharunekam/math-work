import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem six_fiber_of_three_pairs {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (y r s t : K)
    (hr : (r + 1) ^ d + r ^ d = y) (hs : (s + 1) ^ d + s ^ d = y)
    (ht : (t + 1) ^ d + t ^ d = y)
    (hrs : r ^ 2 + r ≠ s ^ 2 + s) (hrt : r ^ 2 + r ≠ t ^ 2 + t)
    (hst : s ^ 2 + s ≠ t ^ 2 + t) : 6 ≤ (differenceFiber d (1 : K) y).ncard := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]
  have hswap (x : K) (h : (x + 1) ^ d + x ^ d = y) :
      ((x + 1) + 1) ^ d + (x + 1) ^ d = y := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact h
  have hsub : ({r, r + 1, s, s + 1, t, t + 1} : Set K) ⊆ differenceFiber d 1 y := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr
    · exact hswap r hr
    · exact hs
    · exact hswap s hs
    · exact ht
    · exact hswap t ht
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

end MathFleet.W23.A401119
