namespace ProfiniteDomain.PointBounds

open Polynomial

/-- A monic equation gives a point bound in every characteristic, even on
exceptional fibers where geometric irreducibility can fail. -/
theorem monic_model_points_le (O F : Type*) [CommRing O] [Field F] [Finite F]
    [Algebra O F] (d : ℕ) (P : Polynomial (MvPolynomial (Fin d) O)) (hP : P.Monic) :
    Nat.card ((Polynomial (MvPolynomial (Fin d) O) ⧸ Ideal.span {P}) →ₐ[O] F) ≤
      P.natDegree * Nat.card F ^ d := by
  classical
  letI := Fintype.ofFinite F
  let ev (x : Fin d → F) := MvPolynomial.eval₂Hom (algebraMap O F) x
  let h (x : Fin d → F) := P.map (ev x)
  let T : Finset ((Fin d → F) × F) := Finset.univ.filter fun v => P.eval₂ (ev v.1) v.2 = 0
  have hsub : T ⊆ Finset.univ.biUnion (fun x : Fin d → F => {x} ×ˢ (h x).roots.toFinset) := by
    intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨v.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hP.map (ev v.1)).ne_zero).mpr
    change (P.map (ev v.1)).eval v.2 = 0
    simpa only [Polynomial.eval_map] using (Finset.mem_filter.mp hv).2
  have bound : T.card ≤ (Finset.univ : Finset (Fin d → F)).card * P.natDegree := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro x _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  rw [card_hypersurface_quotient_hom_eq_zeroSet, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, mul_comm] using bound

end ProfiniteDomain.PointBounds
