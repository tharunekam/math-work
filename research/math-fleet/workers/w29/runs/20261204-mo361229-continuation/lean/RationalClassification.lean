import RationalEmbedding

namespace ProfiniteDomain.IntegerCompletion

open OMA.S_mo_361229 ProfiniteDomain.ArithmeticInvariants

/-- A finite-type completion determines which natural numbers are invertible. -/
theorem natCast_isUnit_of_completion_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (n : ℕ) (hu : IsUnit (n : R)) : IsUnit (n : S) := by
  by_contra h
  obtain ⟨I, hI, hm⟩ := exists_max_ideal_of_mem_nonunits h
  letI : I.IsMaximal := hI
  letI := Ideal.Quotient.field I
  letI : Finite (S ⧸ I) := ProfiniteDomain.Arithmetic.finite_closed_residue S ⟨I, hI⟩
  obtain ⟨g⟩ := finiteFieldPoints_equiv e (S ⧸ I)
  have hu' := hu.map (g.symm (Ideal.Quotient.mk I))
  have hn : (n : S ⧸ I) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  rw [map_natCast, hn] at hu'
  exact not_isUnit_zero hu'

/-- A subring of the rational numbers is determined by its invertible natural numbers. -/
theorem rat_mem_range_iff_den_isUnit {R : Type*} [CommRing R]
    (ι : R →+* ℚ) (hi : Function.Injective ι) (q : ℚ) :
    q ∈ ι.range ↔ IsUnit (q.den : R) := by
  constructor
  · rintro ⟨x, rfl⟩
    let t := ι x
    have rel : x * (t.den : R) = (t.num : R) := by
      apply hi
      simpa only [map_mul, map_natCast, map_intCast] using Rat.mul_den_eq_num t
    have hc : IsCoprime (t.num : R) (t.den : R) := by
      simpa using t.isCoprime_num_den.map (Int.castRingHom R)
    exact hc.symm.isUnit_of_dvd ⟨x, by rw [mul_comm, rel]⟩
  · intro hu
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨(q.num : R) * u, ?_⟩
    have hv : (q.den : ℚ) * ι u = 1 := by
      simpa only [map_mul, map_natCast, map_one] using congrArg ι hu
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ℚ) ≠ 0)
    rw [map_mul, map_intCast, mul_assoc, mul_comm (ι u), hv, mul_one, Rat.mul_den_eq_num]

/-- Two finite-type commutative rings with isomorphic profinite completions are
isomorphic if the first embeds in the rational numbers. -/
theorem rational_source_ringEquiv (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (ι : R →+* ℚ) (hi : Function.Injective ι) (e : profCompl R ≃+* profCompl S) :
    Nonempty (R ≃+* S) := by
  obtain ⟨j, hj⟩ := rational_source_embedding_transfer R S ι hi e
  have hr : ι.range = j.range := by
    ext q
    rw [rat_mem_range_iff_den_isUnit ι hi, rat_mem_range_iff_den_isUnit j hj]
    exact ⟨natCast_isUnit_of_completion_equiv e _, natCast_isUnit_of_completion_equiv e.symm _⟩
  let left : R ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  let right : S ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  exact ⟨left.trans ((RingEquiv.subringCongr hr).trans right.symm)⟩

end ProfiniteDomain.IntegerCompletion
