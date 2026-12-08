import Init

namespace SquareAdditiveSearch

/-- In an ordered positive factor pair with product K * L and L < K, any
    factor divisible by K must be the larger one. The smaller one is < K. -/
private theorem large_factor {K L r s : Nat} (hL : L < K) (hr : 0 < r)
    (hrs : r ≤ s) (prod : r * s = K * L) (div : K ∣ r ∨ K ∣ s) :
    r < K ∧ K ∣ s := by
  have hK : 0 < K := by omega
  have hs : 0 < s := by omega
  rcases div with h | h
  · obtain ⟨a, ha⟩ := h
    have apos : 0 < a := by
      apply Decidable.byContradiction
      intro hz
      have az : a = 0 := by omega
      simp [az] at ha
      omega
    have eq : K * (a * s) = K * L := by
      rw [← Nat.mul_assoc, ← ha]
      exact prod
    have eq' := Nat.eq_of_mul_eq_mul_left hK eq
    have h₁ := Nat.le_of_dvd hr (show K ∣ r from ⟨a, ha⟩)
    have h₂ := Nat.le_mul_of_pos_left s apos
    omega
  · obtain ⟨a, ha⟩ := h
    have apos : 0 < a := by
      apply Decidable.byContradiction
      intro hz
      have az : a = 0 := by omega
      simp [az] at ha
      omega
    have eq : K * (r * a) = K * L := by
      calc
        K * (r * a) = r * (K * a) := by rw [Nat.mul_left_comm]
        _ = r * s := by rw [← ha]
        _ = K * L := prod
    have eq' := Nat.eq_of_mul_eq_mul_left hK eq
    have h₂ := Nat.le_mul_of_pos_right r apos
    exact ⟨by omega, ⟨a, ha⟩⟩

/-- Two translates of the same number by residues in [0,K) cannot both
    be multiples of K unless the two residues coincide. -/
private theorem offset_unique {K m a b : Nat} (ha : a < K) (hb : b < K)
    (ha' : K ∣ m + a) (hb' : K ∣ m + b) : a = b := by
  obtain ⟨s, hs⟩ := ha'
  obtain ⟨t, ht⟩ := hb'
  by_cases st : s < t
  · have l := Nat.mul_le_mul_left K (show s + 1 ≤ t by omega)
    rw [Nat.mul_succ, ← hs, ← ht] at l
    omega
  by_cases ts : t < s
  · have l := Nat.mul_le_mul_left K (show t + 1 ≤ s by omega)
    rw [Nat.mul_succ, ← ht, ← hs] at l
    omega
  have eq : s = t := by omega
  rw [eq, ← ht] at hs
  omega

/-- For two distinct positive differences of squares with common smaller
    root u, a block K that divides one signed factor in each pair cannot
    exceed both complementary factors of the two products. -/
theorem common_root_block_bound {K L₁ L₂ u v w : Nat}
    (hK : 0 < K) (h₁ : u < v) (h₂ : u < w) (distinct : L₁ ≠ L₂)
    (prod₁ : (v-u)*(v+u) = K*L₁) (prod₂ : (w-u)*(w+u) = K*L₂)
    (div₁ : K ∣ v-u ∨ K ∣ v+u) (div₂ : K ∣ w-u ∨ K ∣ w+u) :
    K ≤ max L₁ L₂ := by
  apply Decidable.byContradiction
  intro tooLarge
  have l₁ : L₁ < K := by have h := Nat.le_max_left L₁ L₂; omega
  have l₂ : L₂ < K := by have h := Nat.le_max_right L₁ L₂; omega
  obtain ⟨small₁, big₁⟩ := large_factor l₁ (show 0 < v-u by omega)
    (show v-u ≤ v+u by omega) prod₁ div₁
  obtain ⟨small₂, big₂⟩ := large_factor l₂ (show 0 < w-u by omega)
    (show w-u ≤ w+u by omega) prod₂ div₂
  have e₁ : v+u = (u+u)+(v-u) := by omega
  have e₂ : w+u = (u+u)+(w-u) := by omega
  rw [e₁] at big₁
  rw [e₂] at big₂
  have same := offset_unique small₁ small₂ big₁ big₂
  have vw : v = w := by omega
  rw [vw, prod₂] at prod₁
  exact distinct (Nat.eq_of_mul_eq_mul_left hK prod₁.symm)

end SquareAdditiveSearch

#print axioms SquareAdditiveSearch.common_root_block_bound
