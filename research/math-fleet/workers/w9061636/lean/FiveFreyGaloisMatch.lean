import FiveFreySpecialFibre

open Polynomial
namespace BealCM.FiveFibre

private theorem near_expansion {R : Type*} [CommRing R] (u b e : R) :
    (b+5*e)^6+50*u*(b+5*e)^3-b^5*(b+5*e)+125*u^2 =
      25*(2*u*b^3+b^5*e+5*(BealCM.clusteredError u b).eval e) := by
  simp [BealCM.clusteredError]
  ring

/-- The same Kummer centre determines the Hensel root uniquely. Cancelling
25 in the sextic and reducing the linear coefficient b^5 shows the difference
quotient is a unit modulo the residue map, and in particular nonzero. -/
theorem unique_frey_match {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 5]
    (red : R→+*k) (u b r s : R) (h₅ : (5:R)≠0) (hb : red b≠0)
    (hr : (5:R)∣r-b) (hs : (5:R)∣s-b)
    (hFr : r^6+50*u*r^3-b^5*r+125*u^2=0) (hFs : s^6+50*u*s^3-b^5*s+125*u^2=0) : r=s := by
  obtain ⟨e,he⟩ := hr
  obtain ⟨f,hf⟩ := hs
  have rform : r=b+5*e := by linear_combination he
  have sform : s=b+5*f := by linear_combination hf
  rw [rform,near_expansion] at hFr
  rw [sform,near_expansion] at hFs
  have h₂₅ : (25:R)≠0 := by
    convert mul_ne_zero h₅ h₅ using 1 <;> norm_num
  have hr' := (mul_eq_zero.mp hFr).resolve_left h₂₅
  have hs' := (mul_eq_zero.mp hFs).resolve_left h₂₅
  obtain ⟨v,hv⟩ := sub_dvd_eval_sub e f (BealCM.clusteredError u b)
  have hdiv : (e-f)*(b^5+5*v)=0 := by linear_combination hr'-hs'-5*hv
  have nonzero : b^5+5*v≠0 := by
    intro hx
    have hi : red b ^ 5 + (5 : k) * red v = 0 := by
      simpa only [_root_.map_add, _root_.map_pow, _root_.map_mul,
        _root_.map_ofNat, _root_.map_zero] using congrArg red hx
    have hchar : (5:k)=0 := CharP.cast_eq_zero k 5
    rw [hchar, zero_mul, add_zero] at hi
    exact pow_ne_zero 5 hb hi
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hdiv).resolve_right nonzero)
  rw [rform,sform,eq]

/-- Every automorphism fixing the Frey coefficients carries the near-b root
to the unique root near its image of b. This identifies the Galois action
on the actual Frey sextic roots with the action on the Kummer centres. -/
theorem galois_frey_match {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 5]
    (red : R→+*k) (σ : R≃+*R) (b a u r s : R) (h₅ : (5:R)≠0) (hb : red (σ b)≠0)
    (hf : σ u=u) (ha : σ a=a) (hpow : b^5=a) (hr : (5:R)∣r-b) (hs : (5:R)∣s-σ b)
    (hFr : r^6+50*u*r^3-a*r+125*u^2=0) (hFs : s^6+50*u*s^3-a*s+125*u^2=0) : σ r=s := by
  have hp : (σ b)^5=a := by rw [←map_pow,hpow,ha]
  refine unique_frey_match red u (σ b) (σ r) s h₅ hb ?_ hs ?_ ?_
  · obtain ⟨w, hw⟩ := hr
    refine ⟨σ w, ?_⟩
    calc
      σ r - σ b = σ (r - b) := (_root_.map_sub σ r b).symm
      _ = σ (5 * w) := congrArg σ hw
      _ = 5 * σ w := by rw [_root_.map_mul, _root_.map_ofNat]
  · have he := congrArg σ hFr
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero,hf,ha,hp] using he
  · simpa only [hp] using hFs

#print axioms unique_frey_match
#print axioms galois_frey_match
end BealCM.FiveFibre
