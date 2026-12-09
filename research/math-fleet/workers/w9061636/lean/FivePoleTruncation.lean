import FivePoleRootStep
import Mathlib.Algebra.Polynomial.Coeff

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower

/-- Divisibility by a constant in the double cover is coordinatewise,
also when the constant is an arbitrarily high power of the uniformizer. -/
theorem scalar_dvd_iff_coeff {R:Type*} [CommRing R] (P:R[X]) (c:R)
    (z:doubleCover P) : scalar P c∣z ↔ (∀j,c∣z.re.coeff j) ∧ ∀j,c∣z.im.coeff j := by
  constructor
  · rintro ⟨u,rfl⟩
    constructor
    · intro j; exact ⟨u.re.coeff j,by simp [scalar,QuadraticAlgebra.re_mul,coeff_C_mul]⟩
    · intro j; exact ⟨u.im.coeff j,by simp [scalar,QuadraticAlgebra.im_mul,coeff_C_mul]⟩
  · rintro ⟨hr,hi⟩
    obtain ⟨U,hU⟩:=(C_dvd_iff_dvd_coeff c z.re).mpr hr
    obtain ⟨V,hV⟩:=(C_dvd_iff_dvd_coeff c z.im).mpr hi
    refine ⟨(⟨U,V⟩:doubleCover P),QuadraticAlgebra.ext ?_ ?_⟩
    · simpa [scalar,QuadraticAlgebra.re_mul] using hU
    · simpa [scalar,QuadraticAlgebra.im_mul] using hV

theorem truncate_id {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (hp:P.natDegree=5)
    (u:doubleCover P) (d:ℕ) (h:pole u≤d) : truncate u d=u := by
  obtain ⟨hr,hi⟩:=(pole_le_iff P hp _ _).mp h
  apply QuadraticAlgebra.ext
  · ext j
    change (cutoff u.re 0 d).coeff j=_
    by_cases H:2*j≤d
    · simp [H]
    · simp [H,hr j (Nat.lt_of_not_ge H)]
  · ext j
    change (cutoff u.im 5 d).coeff j=_
    by_cases H:5+2*j≤d
    · simp [H]
    · simp [H,hi j (Nat.lt_of_not_ge H)]

theorem truncate_affine {R:Type*} [CommRing R] (P:R[X]) (u v:doubleCover P) (c:R) (d:ℕ) :
    truncate (u+scalar P c*v) d=truncate u d+scalar P c*truncate v d := by
  apply QuadraticAlgebra.ext
  · ext j
    change (cutoff _ 0 d).coeff j=_
    by_cases H:2*j≤d <;> simp [truncate,cutoff_coeff,scalar,QuadraticAlgebra.re_mul,coeff_C_mul,H]
  · ext j
    change (cutoff _ 5 d).coeff j=_
    by_cases H:5+2*j≤d <;> simp [truncate,cutoff_coeff,scalar,QuadraticAlgebra.im_mul,coeff_C_mul,H]

theorem reduce_truncate {R k:Type*} [CommRing R] [CommRing k] (q:R→+*k)
    (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (u:doubleCover P) (d:ℕ) :
    doubleCoverMap q P Q eq (truncate u d)=truncate (doubleCoverMap q P Q eq u) d := by
  apply QuadraticAlgebra.ext
  · ext j
    change ((cutoff u.re 0 d).map q).coeff j=(cutoff (u.re.map q) 0 d).coeff j
    by_cases H:2*j≤d <;> simp [coeff_map,cutoff_coeff,H]
  · ext j
    change ((cutoff u.im 5 d).map q).coeff j=(cutoff (u.im.map q) 5 d).coeff j
    by_cases H:5+2*j≤d <;> simp [coeff_map,cutoff_coeff,H]

/-- A pole bound after reduction says exactly that all the discarded
coefficients are divisible by the vertical parameter. -/
theorem first_high_coefficients {R k:Type*} [CommRing R] [CommRing k] [IsDomain k]
    (q:R→+*k) (π:R) (K:RingHom.ker q=Ideal.span {π}) (P:R[X]) (Q:k[X])
    (eq:P.map q=Q) (hq:Q.natDegree=5) (u:doubleCover P) (d:ℕ)
    (h:pole (doubleCoverMap q P Q eq u)≤d) : scalar P π∣u-truncate u d := by
  have rz:doubleCoverMap q P Q eq (u-truncate u d)=0:=by
    rw [map_sub,reduce_truncate,truncate_id Q hq _ _ h,sub_self]
  obtain ⟨hr,hi⟩:=(doubleCoverMap_kernel q P Q eq _).mp rz
  exact (scalar_dvd_iff_coeff P _ _).mpr ⟨fun j=>Ideal.mem_span_singleton.mp (K ▸
    RingHom.mem_ker.mpr (hr j)),fun j=>Ideal.mem_span_singleton.mp (K ▸ RingHom.mem_ker.mpr (hi j))⟩

#print axioms scalar_dvd_iff_coeff
#print axioms truncate_affine
#print axioms first_high_coefficients
end
end BealCM.FiveFibre.OddPole
