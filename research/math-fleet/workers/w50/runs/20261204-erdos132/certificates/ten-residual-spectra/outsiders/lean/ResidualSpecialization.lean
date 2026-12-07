import Mathlib

/-! Exact reduction of an integer polynomial at a real root of a monic irreducible polynomial. -/

namespace Erdos132.ResidualSpecialization

open Polynomial

theorem rational_irreducible {S : Type*} [CommRing S] [IsDomain S]
    (f : Polynomial ℤ) (monic : f.Monic) (φ : ℤ →+* S)
    (finite_irreducible : Irreducible (f.map φ)) :
    Irreducible (f.map (algebraMap ℤ ℚ)) :=
  (monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (Polynomial.Monic.irreducible_of_irreducible_map φ f monic finite_irreducible)

/-- Every integer equation satisfied at the physical real root holds on the split residue row. -/
theorem reduce_zero {S : Type*} [CommRing S] (f : Polynomial ℤ) (monic : f.Monic)
    (irreducible : Irreducible (f.map (algebraMap ℤ ℚ)))
    (realEval : Polynomial ℚ →+* ℝ) (finiteEval : Polynomial ℤ →+* S)
    (realRoot : realEval (f.map (algebraMap ℤ ℚ)) = 0) (finiteRoot : finiteEval f = 0)
    (g : Polynomial ℤ) (physical : realEval (g.map (algebraMap ℤ ℚ)) = 0) :
    finiteEval g = 0 := by
  have divQ : f.map (algebraMap ℤ ℚ) ∣ g.map (algebraMap ℤ ℚ) := by
    apply irreducible.dvd_iff_not_isCoprime.mpr
    rintro ⟨a,b,one⟩
    have h := congrArg realEval one
    simp only [map_add, map_mul, realRoot, physical, mul_zero, zero_add, map_one] at h
    exact zero_ne_one h
  have castInj : Function.Injective (algebraMap ℤ ℚ) := by
    intro a b equal
    exact_mod_cast equal
  have divZ := (Polynomial.map_dvd_map (algebraMap ℤ ℚ) castInj monic).mp divQ
  obtain ⟨u,rfl⟩ := divZ
  rw [map_mul, finiteRoot, zero_mul]

/-- A divided distance needs its denominator to survive at both evaluations. -/
theorem distinguish_ratios {S : Type*} [Field S]
    (f : Polynomial ℤ) (monic : f.Monic)
    (irreducible : Irreducible (f.map (algebraMap ℤ ℚ)))
    (realEval : Polynomial ℚ →+* ℝ) (finiteEval : Polynomial ℤ →+* S)
    (realRoot : realEval (f.map (algebraMap ℤ ℚ)) = 0) (finiteRoot : finiteEval f = 0)
    (a b c d : Polynomial ℤ)
    (rb : realEval (b.map (algebraMap ℤ ℚ)) ≠ 0)
    (rd : realEval (d.map (algebraMap ℤ ℚ)) ≠ 0)
    (fb : finiteEval b ≠ 0) (fd : finiteEval d ≠ 0)
    (apart : finiteEval a / finiteEval b ≠ finiteEval c / finiteEval d) :
    realEval (a.map (algebraMap ℤ ℚ)) / realEval (b.map (algebraMap ℤ ℚ)) ≠
      realEval (c.map (algebraMap ℤ ℚ)) / realEval (d.map (algebraMap ℤ ℚ)) := by
  intro same
  have cross := (div_eq_div_iff rb rd).mp same
  have physical : realEval ((a*d-c*b).map (algebraMap ℤ ℚ)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul]
    exact sub_eq_zero.mpr cross
  have reduced := reduce_zero f monic irreducible realEval finiteEval realRoot finiteRoot
    (a*d-c*b) physical
  simp only [map_sub,map_mul,sub_eq_zero] at reduced
  exact apart ((div_eq_div_iff fb fd).mpr reduced)

#print axioms rational_irreducible
#print axioms reduce_zero
#print axioms distinguish_ratios

end Erdos132.ResidualSpecialization
