import CubicInverseCore

namespace E138Regularity.Higher

/-- If all initial multiples have short proper digit representations, those
representations are successive multiples of the same short digit vector.
The required properness bound is independent of the number of multiples. -/
theorem confined_proper_progression_multiples {I G : Type*} [AddCommGroup G]
    (embed : (I → ℤ) →+ G) (rad : I → ℤ) (rad_nonneg : ∀ i, 0 ≤ rad i)
    (proper : ∀ a : I → ℤ, embed a = 0 → (∀ i, |a i| ≤ 6 * rad i) → a = 0)
    (d : G) (J : ℕ) (one : 1 ≤ J) (coords : ℕ → I → ℤ)
    (rep : ∀ j ≤ J, embed (coords j) = j • d)
    (short : ∀ j ≤ J, ∀ i, |coords j i| ≤ 2 * rad i) :
    (∀ j ≤ J, coords j = j • coords 1) ∧
    (∀ i, (J : ℤ) * |coords 1 i| ≤ 2 * rad i) := by
  have step_one : embed (coords 1) = d := by simpa using rep 1 one
  have start : coords 0 = 0 := by
    apply proper
    · simpa using rep 0 (Nat.zero_le _)
    · intro i
      have bound := short 0 (Nat.zero_le _) i
      have nonneg := rad_nonneg i
      omega
  have step (j : ℕ) (hj : j < J) : coords (j+1) = coords j + coords 1 := by
    let v := coords (j+1) - coords j - coords 1
    have hz : embed v = 0 := by
      simp only [v, map_sub, rep (j+1) (by omega), rep j (by omega), step_one, succ_nsmul]
      abel
    have bound (i : I) : |v i| ≤ 6 * rad i := by
      obtain ⟨al, ar⟩ := abs_le.mp (short (j+1) (by omega) i)
      obtain ⟨bl, br⟩ := abs_le.mp (short j (by omega) i)
      obtain ⟨cl, cr⟩ := abs_le.mp (short 1 one i)
      change |coords (j+1) i - coords j i - coords 1 i| ≤ 6 * rad i
      apply abs_le.mpr
      constructor <;> omega
    have eqn := proper v hz bound
    funext i
    have he := congrFun eqn i
    change coords (j+1) i - coords j i - coords 1 i = 0 at he
    change coords (j+1) i = coords j i + coords 1 i
    omega
  have all_j (j : ℕ) : j ≤ J → coords j = j • coords 1 := by
    induction j with
    | zero => intro _; simpa using start
    | succ j ih =>
        intro hj
        rw [step j (by omega), ih (by omega), succ_nsmul]
  refine ⟨fun j hj => all_j j hj, ?_⟩
  intro i
  have b := short J (Nat.le_refl _) i
  rw [all_j J (Nat.le_refl _)] at b
  simpa [Pi.smul_apply, nsmul_eq_mul, abs_mul] using b

end E138Regularity.Higher
