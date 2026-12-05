import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LobachevskyCapacity

variable {S : Type*} [Fintype S]

/-- Several lines through one point cannot reuse any other point. -/
theorem pencil_bound {I : Type*} [Fintype I] {D : Set S} {x : S}
    (hx : x ∈ D) (line : I → Set S) (q : ℕ)
    (mark : ∀ i, x ∈ line i) (inside : ∀ i, line i ⊆ D)
    (size : ∀ i, (line i).ncard = q + 1)
    (unique : ∀ i j y, y ∈ line i → y ∈ line j → y ≠ x → i = j) :
    Fintype.card I * q + 1 ≤ D.ncard := by
  classical
  let row (i : I) := (line i).toFinset.erase x
  have rowSize (i : I) : (row i).card = q := by
    have hs := size i
    have he := Finset.card_erase_add_one (s := (line i).toFinset)
      (a := x) (by simpa using mark i)
    rw [← Set.ncard_eq_toFinset_card'] at he
    dsimp [row]
    omega
  have hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint row := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hy' : y ≠ x ∧ y ∈ line i := by simpa [row] using hy
    have hz' : y ≠ x ∧ y ∈ line j := by simpa [row] using hz
    exact hij (unique i j y hy'.2 hz'.2 hy'.1)
  have hsub : Finset.univ.biUnion row ⊆ D.toFinset.erase x := by
    intro y hy
    obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hy
    have hi : y ≠ x ∧ y ∈ line i := by simpa [row] using hyi
    simpa using And.intro hi.1 (inside i hi.2)
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at h
  simp only [rowSize, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
  have he := Finset.card_erase_add_one (s := D.toFinset)
    (a := x) (by simpa using hx)
  rw [← Set.ncard_eq_toFinset_card'] at he
  omega

/-- A unital cannot have room for a proper hyperbolic plane of its own line size. -/
theorem unital_parameters_impossible {q m : ℕ} (hq : 0 < q)
    (hin : (q + 3) * q + 1 ≤ m) (hout : m * q + 1 ≤ q^3+1) : False := by
  have h := Nat.mul_le_mul_right q hin
  have hq2 : 0 < q*q := Nat.mul_pos hq hq
  simp only [Nat.add_mul, Nat.one_mul, pow_succ, pow_zero, Nat.mul_assoc,
    Nat.one_mul, Nat.succ_mul] at h hout
  omega

/-- Counting incidences inside a proposed plane excludes either Hering space. -/
theorem hering_parameters_impossible {m r b : ℕ} (hpar : 11 ≤ r)
    (hp : m = r * 8 + 1) (hout : m * 8 + 1 ≤ 729) (hflags : m * r = b * 9) :
    False := by
  have hr : r = 11 := by omega
  have hm : m = 89 := by omega
  subst r
  subst m
  omega

end LobachevskyCapacity
