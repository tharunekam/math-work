import W18Sidon
import BipartiteMoore
import Mathlib

namespace W68CyclicSidon

open W18Sidon Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- In a regular, loop-free sum graph either every doubled element is permitted
or none is. The group order can have either parity. -/
theorem double_dichotomy (A : Finset Γ) {k : ℕ}
    (regular : ∀ x : Γ, (sumGraph A).degree x = k) :
    (∀ x : Γ, x + x ∈ A) ∨ (∀ x : Γ, x + x ∉ A) := by
  by_cases hex : ∃ x : Γ, x + x ∈ A
  · obtain ⟨x, hx⟩ := hex
    left
    intro y
    by_contra hy
    have low := regular x
    have high := regular y
    rw [degree_sumGraph, if_pos hx] at low
    rw [degree_sumGraph, if_neg hy] at high
    have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨x + x, hx⟩)
    omega
  · exact Or.inr (fun x hx => hex ⟨x, hx⟩)

/-- If the doubling image has a nonzero element, a regular strong Sidon sum
graph must omit the entire doubling image. -/
theorem avoids_doubles (A : Finset Γ) (hs : IsSidon (A : Set Γ)) {k : ℕ}
    (regular : ∀ x : Γ, (sumGraph A).degree x = k) (nz : ∃ x : Γ, x + x ≠ 0) :
    ∀ x : Γ, x + x ∉ A := by
  rcases double_dichotomy A regular with every | none
  · obtain ⟨u, hu⟩ := nz
    have hz : (0 : Γ) ∈ A := by simpa using every 0
    have hneg : -(u + u) ∈ A := by simpa only [neg_add_rev] using every (-u)
    rcases hs 0 hz (u + u) (every u) 0 hz (-(u + u)) hneg (by simp) with h | h
    · exact (hu h.1.symm).elim
    · exact (hu h.2.symm).elim
  · exact none

private def colour {n : ℕ} (x : ZMod n) : Bool := decide (x.val % 2 = 0)

/-- Vertices with representatives of the same parity have a sum that doubles
some group element, regardless of whether the modulus is even or odd. -/
private theorem double_of_same_colour {n : ℕ} [NeZero n] {x y : ZMod n} (h : colour x = colour y) :
    ∃ u : ZMod n, u + u = x + y := by
  have hpar : x.val % 2 = y.val % 2 := by
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0 <;>
      simp [colour, hx, hy] at h <;> omega
  let a := (x.val + y.val) / 2
  have ha : a + a = x.val + y.val := by dsimp [a]; omega
  refine ⟨(a : ZMod n), ?_⟩
  calc
    (a : ZMod n) + a = ((a + a : ℕ) : ZMod n) := (Nat.cast_add _ _).symm
    _ = ((x.val + y.val : ℕ) : ZMod n) := congrArg (fun t : ℕ => (t : ZMod n)) ha
    _ = x + y := by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- All regular strong Sidon sum graphs on cyclic groups of order at least
three are bipartite. -/
theorem cyclic_two_colour {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (ZMod n))
    (hs : IsSidon (A : Set (ZMod n))) (regular : ∀ x, (sumGraph A).degree x = k) :
    ∃ col : ZMod n → Bool, ∀ {v w}, (sumGraph A).Adj v w → col v ≠ col w := by
  have nz : (1 : ZMod n) + 1 ≠ 0 := by
    intro h
    have cast : ((2 : ℕ) : ZMod n) = 0 := by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < n)
      ((ZMod.natCast_eq_zero_iff 2 n).mp cast)
  refine ⟨colour, ?_⟩
  intro v w hvw same
  obtain ⟨u, hu⟩ := double_of_same_colour same
  exact avoids_doubles A hs regular ⟨1, nz⟩ u (hu.symm ▸ hvw.2)

/-- No cyclic strong Sidon sum graph realizes any order in a sufficiently
high registered band, including its even orders. -/
theorem cyclic_sumGraph_absent {n k c : ℕ} [NeZero n] (large : 4 * (c + 3) + 4 ≤ k)
    (lower : (k + c + 1) ^ 2 ≤ n) (upper : n < (k + c + 3) ^ 2)
    (A : Finset (ZMod n)) (hs : IsSidon (A : Set (ZMod n))) :
    ¬ ∀ x, (sumGraph A).degree x = k := by
  intro regular
  obtain ⟨col, proper⟩ := cyclic_two_colour (by nlinarith : 3 ≤ n) A hs regular
  have bound := W68BipartiteMoore.bipartite_moore (sumGraph A) col proper
    (by omega : 0 < k) regular (sumGraph_c4_free A hs)
  rw [ZMod.card n] at bound
  exact (Nat.not_lt_of_ge bound) (W68BipartiteMoore.band_lt_bipartite_order large upper)

end W68CyclicSidon
