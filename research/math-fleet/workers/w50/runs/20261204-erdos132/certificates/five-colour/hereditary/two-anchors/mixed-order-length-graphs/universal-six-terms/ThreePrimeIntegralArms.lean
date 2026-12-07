import ThreePrimePhysicalContact
import ThreePrimeUniversalArms

open scoped ComplexConjugate
namespace Erdos132.ThreePrimeBalance
open Erdos132.ThirtyStarSieve

variable {R K : Type*} [CommRing R] [Field K]

/-- The two directions satisfy the original characteristic-zero strict
star conditions and the nonzero comparison has torsion doubled phase. -/
def strictPure (emb : R →+* ℂ) (n : ℕ) (b q : Rˣ) : Prop :=
  let B := emb (b:R)
  let Q := emb (q:R)
  ∃ eta : ℂ, B^n=1 ∧ Q^n=1 ∧ eta^n=1 ∧
    (1/2:ℝ)<B.re ∧ (1/2:ℝ)<Q.re ∧ B≠1 ∧ Q≠1 ∧
    ‖1-B-Q‖≤1 ∧ 1-B-Q=eta*conj (1-B-Q)

/-- A proposed continuation through the normalized old ray 1.
The two differences to the other old rays are allowed to vanish in the
residue field. Every surviving comparison has to satisfy strictPure. -/
def integralArm (emb : R →+* ℂ) (red : R →+* K) (n : ℕ) (b c : Rˣ) : Prop :=
  ∃ q : Rˣ, red (q:R)≠1 ∧
    (strictPure emb n b q ∨ 1-red (q:R)=red (b:R)) ∧
    (strictPure emb n c q ∨ 1-red (q:R)=red (c:R))

private theorem integral_to_raw
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K)
    (three : (3:K)=0) (w b c : Rˣ) (std : emb (w:R)=standard)
    {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (arm : integralArm emb red n b c) :
    rawArm (2-red (w:R)) (red (b:R)) (red (c:R)) := by
  obtain ⟨q,nonone,left,right⟩ := arm
  have convertPure (u : Rˣ) (h : strictPure emb n u q) :
      allowed (2-red (w:R)) (red (u:R)) (red (q:R)) := by
    obtain ⟨eta,ut,qt,et,ur,qr,u1,q1,len,eq⟩ := h
    exact from_integral_units emb inj red three w u q std hn even hz eta
      ut qt et ur qr u1 q1 len eq
  exact ⟨red (q:R),nonone,left.imp (convertPure b) id,right.imp (convertPure c) id⟩

/-- The three genuinely geometric arms cannot occur at the distinct old
rays 1,r,s in the integral chart of a prime above three. This statement
contains neither a discrete logarithm nor a finite-field embedding input. -/
theorem no_three_integral_continuations
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K)
    (three : (3:K)=0) (w r s : Rˣ) (std : emb (w:R)=standard)
    {n : ℕ} (hn : 0<n) (even : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (r1 : red (r:R)≠1) (s1 : red (s:R)≠1) (rs : red (r:R)≠red (s:R))
    (one : integralArm emb red n r s)
    (two : integralArm emb red n r⁻¹ (s/r))
    (threeArms : integralArm emb red n s⁻¹ (r/s)) : False := by
  have wp : IsPrimitiveRoot (emb (w:R)) 30 := std.symm ▸ standard_root
  obtain ⟨fifth,different⟩ := reduce_thirtieth emb inj red (w:R) wp three
  let ru := Units.map red.toMonoidHom
  have non (u : Rˣ) : red (u:R)≠0 := (ru u).ne_zero
  have invval (u : Rˣ) : red ((u⁻¹:Rˣ):R) = 1/red (u:R) := by
    change ((ru (u⁻¹):Kˣ):K)=1/((ru u:Kˣ):K)
    rw [map_inv,Units.val_inv_eq_inv_val,one_div]
  have divval (u v : Rˣ) : red ((u/v:Rˣ):R) = red (u:R)/red (v:R) := by
    change ((ru (u/v):Kˣ):K)=((ru u:Kˣ):K)/((ru v:Kˣ):K)
    rw [map_div,Units.val_div_eq_div_val]
  have f := integral_to_raw emb inj red three w r s std hn even hz one
  have a := integral_to_raw emb inj red three w (r⁻¹) (s/r) std hn even hz two
  have b := integral_to_raw emb inj red three w (s⁻¹) (r/s) std hn even hz threeArms
  rw [invval,divval] at a b
  apply no_three_raw_arms (-red (w:R)) three fifth different (red (r:R)) (red (s:R))
    (non r) (non s) r1 s1 rs
  · simpa only [sub_eq_add_neg] using f
  · simpa only [sub_eq_add_neg] using a
  · simpa only [sub_eq_add_neg] using b

end Erdos132.ThreePrimeBalance

#print axioms Erdos132.ThreePrimeBalance.no_three_integral_continuations
