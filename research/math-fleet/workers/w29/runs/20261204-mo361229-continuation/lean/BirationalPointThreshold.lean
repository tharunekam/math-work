namespace ProfiniteDomain.PointBounds

open scoped nonZeroDivisors

/-- A boundary count of order q^d changes a point count normalized by
q^(d+1) by at most C/q. Both counts may vanish. -/
theorem normalized_count_difference_le {x y q C d : ℕ} (hq : 0 < q)
    (hxy : x ≤ y + C * q ^ d) (hyx : y ≤ x + C * q ^ d) :
    |(x : ℝ) / (q : ℝ) ^ (d + 1) - (y : ℝ) / (q : ℝ) ^ (d + 1)| ≤
      (C : ℝ) / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : (x : ℝ) ≤ (y : ℝ) + (C : ℝ) * (q : ℝ) ^ d := by exact_mod_cast hxy
  have hy : (y : ℝ) ≤ (x : ℝ) + (C : ℝ) * (q : ℝ) ^ d := by exact_mod_cast hyx
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hq' _), div_le_div_iff₀ (pow_pos hq' _) hq']
  have hdiff : |(x : ℝ) - y| ≤ C * (q : ℝ) ^ d := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right hdiff hq'.le

/-- A common principal open transports a uniform relative point-count estimate.
The leading term can depend on the field; in particular, this applies to
periodic multiplicities of embeddings of a constant field. -/
theorem point_threshold_of_common_principal_open
    {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ∈ A⁰) (hb : b ∈ B⁰) (d : ℕ)
    (da : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (db : ringKrullDim B = (d : WithBot ℕ∞) + 1)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b)
    (L : (F : Type) → [Field F] → [Algebra k F] → ℝ)
    (hB : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F →
      |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - L F| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
      |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - L F| ≤ ε := by
  obtain ⟨C, hC⟩ := common_principal_open_point_bound k A B a b ha hb d da db e
  obtain ⟨M, hM⟩ := hB (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨max M N, ?_⟩
  intro F _ _ _ hq
  have qpos : 0 < Nat.card F := Nat.card_pos
  have qpos' : (0 : ℝ) < Nat.card F := by exact_mod_cast qpos
  have large : (C : ℝ) / (ε / 2) ≤ Nat.card F :=
    hN.le.trans (by exact_mod_cast (le_max_right M N).trans hq)
  have small : (C : ℝ) / Nat.card F ≤ ε / 2 := by
    exact (div_le_iff₀ qpos').mpr (by simpa [mul_comm] using (div_le_iff₀ (half_pos hε)).mp large)
  have cmp := (normalized_count_difference_le qpos (hC F).1 (hC F).2).trans small
  have model := hM F ((le_max_left M N).trans hq)
  exact (abs_sub_le _ _ _).trans ((add_le_add cmp model).trans (by linarith))

end ProfiniteDomain.PointBounds
