import Mathlib

namespace E138Regularity.Higher
open scoped BigOperators

/-- Mixed forward differences in the actual cyclic shift values.
The head acts last, so adding one extra shift subtracts the two
translated values of the previously formed difference. -/
def mixedPhaseDifference {R : Type*} [CommRing R] : List R → (R → R) → R → R
  | [], f, x => f x
  | a::hs, f, x => mixedPhaseDifference hs f (x+a)-mixedPhaseDifference hs f x

private theorem mixed_unit_commute {R : Type*} [CommRing R]
    (hs : List R) (f : R → R) (x : R) :
    mixedPhaseDifference hs (fwdDiff 1 f) x =
      mixedPhaseDifference hs f (x+1)-mixedPhaseDifference hs f x := by
  induction hs generalizing x with
  | nil => rfl
  | cons a hs ih =>
    simp only [mixedPhaseDifference,ih]
    rw [show x+a+1=x+1+a by abel]
    abel

private theorem shift_from_constant_difference {R : Type*} [CommRing R]
    (f : R → R) (c : R) (unit : ∀ x, f (x+1)-f x=c) (n : ℕ) (x : R) :
    f (x+(n:R))-f x=(n:R)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := unit (x+(n:R))
    rw [Nat.cast_succ,← add_assoc]
    linear_combination step+ih

/-- A constant mixed difference in the unit direction determines all
mixed differences of the same order in arbitrary natural directions. -/
theorem natural_mixed_of_unit_constant {R : Type*} [CommRing R]
    (hs : List ℕ) (f : R → R) (c : R)
    (unit : ∀ y, ((fwdDiff (1:R))^[hs.length] f) y=c) (x : R) :
    mixedPhaseDifference (hs.map (fun a : ℕ => (a:R))) f x =
      (hs.map (fun a : ℕ => (a:R))).prod*c := by
  induction hs generalizing f x with
  | nil => simpa only [mixedPhaseDifference,List.map_nil,List.prod_nil,one_mul] using unit x
  | cons a t ih =>
    let h := t.map (fun j:ℕ => (j:R))
    have tailUnit (y : R) : ((fwdDiff (1:R))^[t.length] (fwdDiff 1 f)) y=c := by
      simpa only [List.length_cons,Function.iterate_succ_apply] using unit y
    have every (y : R) : mixedPhaseDifference h f (y+1)-mixedPhaseDifference h f y=h.prod*c := by
      rw [← mixed_unit_commute]
      exact ih (fwdDiff 1 f) tailUnit y
    have e := shift_from_constant_difference (mixedPhaseDifference h f) (h.prod*c) every a x
    simpa only [List.map_cons,List.prod_cons,mixedPhaseDifference,mul_assoc] using e

/-- Gowers' mixed polarization identity for arbitrary directions in
the actual cyclic group, including zero and repeated directions. -/
theorem cyclic_mixed_power {p : ℕ} [NeZero p] (hs : List (ZMod p)) (x : ZMod p) :
    mixedPhaseDifference hs (fun t => t^hs.length) x =
      hs.prod*(hs.length.factorial:ZMod p) := by
  let ns := hs.map ZMod.val
  have lifts : ns.map (fun a:ℕ => (a:ZMod p))=hs := by
    change (hs.map ZMod.val).map (fun a:ℕ => (a:ZMod p))=hs
    induction hs with
    | nil => rfl
    | cons a hs ih => simp only [List.map_cons,ZMod.natCast_zmod_val,ih]
  have len : ns.length=hs.length := by simp [ns]
  have unit (y : ZMod p) :
      ((fwdDiff (1:ZMod p))^[ns.length] (fun t => t^hs.length)) y=(hs.length.factorial:ZMod p) := by
    rw [len]
    exact congrFun (fwdDiff_iter_eq_factorial (R:=ZMod p) (n:=hs.length)) y
  simpa only [lifts] using natural_mixed_of_unit_constant ns (fun t => t^hs.length) _ unit x

/-- Integrating the top multilinear frequency term produces a genuine
global polynomial phase. The remaining part is independent of position
x and may be absorbed as a row-dependent constant phase. -/
theorem cyclic_mixed_power_affine {p : ℕ} [NeZero p] (hs : List (ZMod p)) (x : ZMod p) :
    let F := fun t:ZMod p => t^(hs.length+1)
    mixedPhaseDifference hs F x =
      mixedPhaseDifference hs F 0 + x*hs.prod*((hs.length+1).factorial:ZMod p) := by
  intro F
  have e := cyclic_mixed_power (x::hs) (0:ZMod p)
  change mixedPhaseDifference hs F (0+x)-mixedPhaseDifference hs F 0 =
    (x*hs.prod)*((hs.length+1).factorial:ZMod p) at e
  rw [zero_add] at e
  linear_combination e

theorem mixed_phase_constant_mul {R : Type*} [CommRing R]
    (hs : List R) (a : R) (f : R → R) (x : R) :
    mixedPhaseDifference hs (fun t => a*f t) x=a*mixedPhaseDifference hs f x := by
  induction hs generalizing x with
  | nil => rfl
  | cons z hs ih => simp only [mixedPhaseDifference,ih,mul_sub]

/-- The coefficient a times the product of all shifts is exactly the
linear frequency removed by twisting with a single normalized monomial. -/
theorem normalized_cyclic_phase {p : ℕ} [Fact p.Prime] (hs : List (ZMod p))
    (valid : ((hs.length+1).factorial:ZMod p)≠0) (a x : ZMod p) :
    let P := fun t : ZMod p => (a/((hs.length+1).factorial:ZMod p))*t^(hs.length+1)
    mixedPhaseDifference hs P x = mixedPhaseDifference hs P 0 + a*hs.prod*x := by
  intro P
  dsimp only [P]
  rw [mixed_phase_constant_mul,mixed_phase_constant_mul,cyclic_mixed_power_affine hs x]
  field_simp [valid] <;> ring

end E138Regularity.Higher
