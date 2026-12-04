import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TraceOneCoord
import FleetResearch.W23.A401119.AbsoluteArtinSchreier

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

/-- Every nontrivial circle coordinate has absolute-trace-one reciprocal. -/
theorem normOneCoord_asTrace_inverse {w : K} {m : ℕ} (hw : w^(2^m+1)=1) (hw1 : w≠1) :
    asTraceSum m (normOneCoord w)⁻¹=1 := by
  let h:=normOneCoord w
  have hy : (w/h)^(2^m)=w/h+1 ∧ (w/h)^2+w/h=(h⁻¹)^2 :=
    normOneCoord_quadratic_root hw hw1
  have hs : (asTraceSum m h⁻¹)^2=1 := calc
    (asTraceSum m h⁻¹)^2=asTraceSum m ((h⁻¹)^2) := (asTraceSum_square m h⁻¹).symm
    _=asTraceSum m ((w/h)^2+w/h) := by rw [hy.2]
    _=(w/h)^(2^m)+w/h := asTraceSum_artinSchreier m (w/h)
    _=1 := by rw [hy.1,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  by_contra he
  exact normOneLift_denom_ne_zero he (by rw [hs,CharTwo.add_self_eq_zero])

/-- Exact image of the circle-coordinate map in the quadratic extension.
Both the base subfield and its absolute trace are expressed using powers in
the same canonical GaloisField as the original conjecture. -/
theorem exists_normOneCoord_iff {m : ℕ} (hm : 0<m) (h : GaloisField 2 (m+m)) :
    (∃ w : GaloisField 2 (m+m), w^(2^m+1)=1 ∧ w≠1 ∧ normOneCoord w=h) ↔
      h≠0 ∧ h^(2^m)=h ∧ asTraceSum m h⁻¹=1 := by
  constructor
  · rintro ⟨w,hw,hw1,rfl⟩
    exact ⟨normOneCoord_ne_zero (normOneCircle_ne_zero hw) hw1,normOneCoord_fixed hw,
      normOneCoord_asTrace_inverse hw hw1⟩
  · rintro ⟨hh,hfix,htrace⟩
    have hinv : (h⁻¹)^(2^m)=h⁻¹ := by rw [inv_pow,hfix]
    have hc : ((h⁻¹)^2)^(2^m)=(h⁻¹)^2 := calc
      ((h⁻¹)^2)^(2^m) = ((h⁻¹)^(2^m))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = _ := by rw [hinv]
    have hzero := asTraceSum_double_of_fixed hc
    obtain ⟨y,hy⟩ := (galoisField_artinSchreier_iff (n:=m+m) (by omega) ((h⁻¹)^2)).mpr hzero
    have he : y^(2^m)+y=1 := calc
      y^(2^m)+y=asTraceSum m (y^2+y) := (asTraceSum_artinSchreier m y).symm
      _=1 := by rw [hy,asTraceSum_square,htrace,one_pow]
    have hyq : y^(2^m)=y+1 := calc
      y^(2^m)=(y^(2^m)+y)+y := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      _=y+1 := by rw [he,add_comm]
    exact normOneCoord_of_quadratic_root hh hfix hyq hy

/-- Each admissible h supplies a trace-one x and explicit square-ratio
parameter w, in the required canonical extension. These are the hypotheses
of trace_one_minus_niho_derivative. -/
theorem exists_trace_one_pair_of_asTrace {m : ℕ} (hm : 0<m) {h : GaloisField 2 (m+m)}
    (hh : h≠0) (hfix : h^(2^m)=h) (htr : asTraceSum m h⁻¹=1) :
    ∃ x w : GaloisField 2 (m+m), normOneCoord w=h ∧ w^(2^m+1)=1 ∧ w≠1 ∧
      x=normOneLift w ∧ x^(2^m)=x+1 ∧ w^2=(x+1)/x := by
  obtain ⟨w,hw,hw1,hc⟩ := (exists_normOneCoord_iff hm h).mpr ⟨hh,hfix,htr⟩
  obtain ⟨hx,hr⟩ := normOneLift_trace_and_ratio hw hw1
  exact ⟨normOneLift w,w,hc,hw,hw1,rfl,hx,hr⟩

end MathFleet.W23.A401119
