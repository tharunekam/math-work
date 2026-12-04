namespace ProfiniteDomain.PointBounds

/-- Every line fiber of a monic hypersurface has at most degree times field size points.
This applies to every parameter, including exceptional parameters. -/
theorem card_monic_scaledLineFiber_le
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (c : Fin n → Fˣ) (a b : Fin n → F) :
    Nat.card {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} ≤
      P.natDegree * Nat.card F := by
  classical
  let ev (t : F) : MvPolynomial (Fin (n + 1)) k →+* F :=
    MvPolynomial.eval₂Hom (algebraMap k F) (scaledLineCoordinates c a b t)
  let Q (t : F) : Polynomial F := P.map (ev t)
  let T : Finset (F × F) := Finset.univ.filter fun z =>
    P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
      (scaledLineCoordinates c a b z.1)) z.2 = 0
  have hbound : T.card ≤ (Finset.univ : Finset F).card * P.natDegree := by
    apply Polynomial.Bivariate.card_le_card_mul_of_fibres Finset.univ T Q
    · intro z hz
      refine ⟨Finset.mem_univ _, (hP.map (ev z.1)).ne_zero, ?_⟩
      change (Q z.1).eval z.2 = 0
      simpa only [Q, Polynomial.eval_map] using (Finset.mem_filter.mp hz).2
    · intro t ht
      exact Polynomial.natDegree_map_le
  have hcard : Nat.card {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ = T.card := hcard
    _ ≤ (Finset.univ : Finset F).card * P.natDegree := hbound
    _ = P.natDegree * Nat.card F := by
      simp only [Finset.card_univ, Nat.card_eq_fintype_card, Nat.mul_comm]

end ProfiniteDomain.PointBounds
