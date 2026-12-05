import BoseChosenGenerator
import CertifiedTraceNorm

/-! Transfer a checked quadratic order and two scalar equations to an integer Sidon bound. -/

namespace W91.CertifiedQuarticInterval

/-- The entire certificate is over the given finite base field. The order
test makes the quadratic algebra a field, and the two scalar tests then
give the interval estimate for its distinguished generator. -/
theorem interval_of_checks {F : Type*} [Field F] [Fintype F]
    (r : ℕ) (hr : 4 ≤ r) (hcard : Fintype.card F = r+1) (t n : F)
    (hc : W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra F (-n) t) ((r+1)^2-1))
    (hquartic : n*t^2-n^2-n-t = 0)
    (hexception : t^3-5*n*t+n^2+n ≠ 0) :
    r+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (r^2-4)) := by
  classical
  let E := QuadraticAlgebra F (-n) t
  let x : E := QuadraticAlgebra.omega
  let m := (r+1)^2-1
  have hm : 0 < m := by
    have he : m = r*(r+2) := Nat.sub_eq_of_eq_add (by ring)
    have hrpos : 0 < r := by omega
    rw [he]
    positivity
  have hsize : (Fintype.card F)^2 = m+1 := by
    rw [hcard]
    exact (Nat.sub_add_cancel (show 0 < (r+1)^2 by positivity)).symm
  have hq : 1 < Fintype.card F := by omega
  obtain ⟨hf,ho⟩ := W91.QuadraticRingCertificate.field_and_order t n m hm hsize hc
  letI : Field E := hf.toField
  let e := QuadraticAlgebra.equivProd (-n) t
  letI : Fintype E := Fintype.ofEquiv (F × F) e.symm
  have hE : Fintype.card E = (Fintype.card F)^2 := by
    calc
      Fintype.card E = Fintype.card (F × F) := Fintype.card_congr e
      _ = (Fintype.card F)^2 := by rw [Fintype.card_prod,pow_two]
  have hp : IsPrimitiveRoot x ((r+1)^2-1) := IsPrimitiveRoot.iff_orderOf.mpr ho
  obtain ⟨ht,hn⟩ := W91.CertifiedTraceNorm.trace_norm_of_checks t n m hm hq hsize hc
  change x + x^(Fintype.card F) = algebraMap F E t at ht
  change x*x^(Fintype.card F) = algebraMap F E n at hn
  rw [hcard] at ht hn
  apply W91.BoseChosenGenerator.interval_of_primitive_point F E r hr hcard hE x hp
  · rw [ht,hn]
    simpa only [map_sub,map_mul,map_pow,map_zero] using
      congrArg (algebraMap F E) hquartic
  · rw [ht,hn]
    have hmap := (algebraMap F E).injective.ne hexception
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using hmap

/-- Prime-order rows may be checked entirely in modular arithmetic. -/
theorem interval_of_prime_row (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (t n : ZMod p)
    (hc : W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) (-n) t) (p^2-1))
    (hquartic : n*t^2-n^2-n-t = 0)
    (hexception : t^3-5*n*t+n^2+n ≠ 0) :
    p ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p-1)^2-4)) := by
  have hsucc : p-1+1 = p := Nat.sub_add_cancel (by omega)
  have hcard : Fintype.card (ZMod p) = p-1+1 := (ZMod.card p).trans hsucc.symm
  have hc' : W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) (-n) t) ((p-1+1)^2-1) := by
    simpa only [hsucc] using hc
  simpa only [hsucc] using
    interval_of_checks (p-1) (by omega) hcard t n hc' hquartic hexception

end W91.CertifiedQuarticInterval
