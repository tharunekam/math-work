import OMAStatements.S_mo_361229

namespace ProfiniteDomain.FiniteExtensions

/-- Every positive degree occurs over the actual given finite coefficient field.
The algebra structure is constructed, rather than replacing the coefficient field
by an abstract field of the same cardinality. -/
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]

end ProfiniteDomain.FiniteExtensions

#print axioms ProfiniteDomain.FiniteExtensions.exists_extension
