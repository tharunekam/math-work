import MannStarFinal
import ThreePrimeSpecialization

namespace Erdos132.ThreePrimeBalance
open scoped ComplexConjugate
open Erdos132.ThirtyStarSieve

/-- An actual pair of oriented unit rays at a pure, short, strict contact
specializes either to a mirror or to one of the eight exact F81 pairs.
The two homomorphisms come from the integral units' complex embedding
and their nonzero reductions. Only the former has to be injective. -/
theorem physical_specialization {U K : Type*} [Group U] [Field K]
    (emb : U →* ℂˣ) (inj : Function.Injective emb) (red : U →* Kˣ)
    (w b q : U) (std : (emb w : ℂ) = standard)
    (x : K) (three : (3:K)=0) (fifth : x^4+x^3+x^2+x+1=0) (different : x≠1)
    (redw : (red w : K) = -x)
    {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (eta : ℂ) (bt : (emb b : ℂ)^n=1) (qt : (emb q : ℂ)^n=1) (et : eta^n=1)
    (br : (1/2:ℝ)<(emb b : ℂ).re) (qr : (1/2:ℝ)<(emb q : ℂ).re)
    (b1 : (emb b : ℂ)≠1) (q1 : (emb q : ℂ)≠1)
    (length : ‖1-(emb b:ℂ)-(emb q:ℂ)‖≤1)
    (reflection : 1-(emb b:ℂ)-(emb q:ℂ)=eta*conj (1-(emb b:ℂ)-(emb q:ℂ))) :
    (red b:K)*(red q:K)=1 ∨ ∃ B Q : ℕ, (B,Q)∈exceptional ∧
      (red b:K)=(2+x)^B ∧ (red q:K)=(2+x)^Q := by
  rcases StarEight.classified hn even hz (emb b:ℂ) (emb q:ℂ) eta bt qt et br qr b1 q1
      length reflection with mirror | ⟨j,k,s,rows,jb,kq,_⟩
  · left
    have e : b*q=1 := by
      apply inj
      apply Units.ext
      simpa using mirror
    have r := congrArg (fun u : U => (red u : K)) e
    simpa using r
  · right
    have exponent (i : ℤ) (u : U) (h : standard^i=(emb u:ℂ)) :
        (red u:K)=(2+x)^(logZeta i) := by
      have hU : w^i=u := by
        apply inj
        apply Units.ext
        simpa only [map_zpow,Units.val_zpow_eq_zpow_val,std] using h
      rw [←hU,map_zpow,Units.val_zpow_eq_zpow_val,redw]
      exact signed_exponent x three fifth different i
    exact ⟨_,_,signed_pair_in_table rows,exponent j b jb,exponent k q kq⟩

/-- Reduction directly from two maps on the integral coefficient ring.
No discrete logarithm, finite field isomorphism or independent assumption
about the reduced standard root is an input. -/
theorem from_integral_units {R K : Type*} [CommRing R] [Field K]
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K)
    (three : (3:K)=0) (w b q : Rˣ) (std : emb (w:R) = standard)
    {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (eta : ℂ) (bt : (emb (b:R))^n=1) (qt : (emb (q:R))^n=1) (et : eta^n=1)
    (br : (1/2:ℝ)<(emb (b:R)).re) (qr : (1/2:ℝ)<(emb (q:R)).re)
    (b1 : emb (b:R)≠1) (q1 : emb (q:R)≠1)
    (length : ‖1-emb (b:R)-emb (q:R)‖≤1)
    (reflection : 1-emb (b:R)-emb (q:R)=eta*conj (1-emb (b:R)-emb (q:R))) :
    red (b:R)*red (q:R)=1 ∨ ∃ B Q : ℕ, (B,Q)∈exceptional ∧
      red (b:R)=(2-red (w:R))^B ∧ red (q:R)=(2-red (w:R))^Q := by
  have hw : IsPrimitiveRoot (emb (w:R)) 30 := std.symm ▸ standard_root
  obtain ⟨fifth,different⟩ := reduce_thirtieth emb inj red (w:R) hw three
  have ie : Function.Injective (Units.map emb.toMonoidHom) := by
    intro a b h
    exact Units.ext (inj (congrArg Units.val h))
  have result := physical_specialization (Units.map emb.toMonoidHom) ie
    (Units.map red.toMonoidHom) w b q std (-red (w:R)) three fifth different (neg_neg _).symm
    hn even hz eta bt qt et br qr b1 q1 length reflection
  simpa only [Units.coe_map,sub_eq_add_neg] using result

end Erdos132.ThreePrimeBalance

#print axioms Erdos132.ThreePrimeBalance.physical_specialization
#print axioms Erdos132.ThreePrimeBalance.from_integral_units
