import FreyRootDifferences
import Mathlib.RingTheory.Valuation.Basic

namespace BealCM

private def diffExponent : Fin 13 → ℕ := ![0,4,6,8,10,12,14,16,18,20,22,24,30]
private def diffWeight : Fin 13 → ℕ := ![6,5,5,4,4,0,0,0,0,0,0,0,0]
private def diffUnitPart (x y : ℤ) : Fin 13 → ℤ := ![
  -12800000*(x^5+y^3)^2,
  -88750000*x^7*y+80000000*x^2*y^4,
  2546875*x^8-8000000*x^3*y^3,
  -76000000*x^4*y^2,
  6390000*x^5*y+640000*y^4,
  248441500*x^6-133056000*x*y^3,
  17280000*x^2*y^2,10443600*x^3*y,193350*x^4,89856*y^2,23760*x*y,2460*x^2,1]

private def diffTerm {K : Type*} [Field K] (x y : ℤ) (z : K) (i : Fin 13) : K :=
  (3:K)^(diffWeight i) * z^(diffExponent i) * (diffUnitPart x y i : K)

private theorem sum_diffTerm {K : Type*} [Field K] (x y : ℤ) (z : K) :
    ∑ i, diffTerm x y z i = freyDifference (x:K) (y:K) z := by
  simp [Fin.sum_univ_succ,diffTerm,diffWeight,diffExponent,diffUnitPart,freyDifference]
  <;> ring

private theorem int_val_nonneg {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (a : ℤ) : 0≤v (a:K) := by
  have hn : ∀ n : ℕ, 0≤v (n:K) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_le_add ih (by simp)
  cases a with
  | ofNat n => simpa using hn n
  | negSucc n => simpa using hn (n+1)

/-- A normalized additive valuation above 3 vanishes on every rational integer
prime to 3. Only the ultrametric inequality and the division algorithm enter. -/
theorem three_unit_int_value {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (h₃ : v (3:K)=1) (a : ℤ) (ha : ¬3∣a) : v (a:K)=0 := by
  have hr : a=3*(a/3)+1 ∨ a=3*(a/3+1)-1 := by omega
  have hpos (k : ℤ) : (0:WithTop ℚ)<v ((3:K)*(k:K)) := by
    rw [v.map_mul,h₃]
    exact lt_of_lt_of_le (by norm_num : (0:WithTop ℚ)<1)
      (by simpa using add_le_add_left (int_val_nonneg v k) (1:WithTop ℚ))
  rcases hr with h|h
  · have he : (a:K)=3*((a/3:ℤ):K)+1 := by exact_mod_cast h
    rw [he,v.map_add_eq_of_lt_right (by simpa using hpos (a/3)),v.map_one]
  · have he : (a:K)=3*((a/3+1:ℤ):K)+(-1) := by
      have he' : (a:K)=3*((a/3+1:ℤ):K)-1 := by exact_mod_cast h
      simpa [sub_eq_add_neg] using he'
    rw [he,v.map_add_eq_of_lt_right (by simpa using hpos (a/3+1))]
    simp

private theorem endpoint_units (x y : ℤ) (hx : ¬3∣x) (hs : ¬3∣x^5+y^3) :
    (¬3∣diffUnitPart x y 0) ∧ (¬3∣diffUnitPart x y 5) := by
  have hp : Prime (3:ℤ) := by norm_num
  constructor
  · change ¬3∣(-12800000:ℤ)*(x^5+y^3)^2
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · norm_num at h
    · exact hs (hp.dvd_of_dvd_pow h)
  · change ¬3∣248441500*x^6-133056000*x*y^3
    intro h
    have hm : (3:ℤ)∣133056000*x*y^3 := ⟨44352000*x*y^3,by ring⟩
    have hd : (3:ℤ)∣248441500*x^6 := by simpa using dvd_add h hm
    rcases hp.dvd_mul.mp hd with h|h
    · norm_num at h
    · exact hx (hp.dvd_of_dvd_pow h)

private def diffOrd (d : ℚ) (i : Fin 13) : ℚ :=
  (diffWeight i : ℚ)+(diffExponent i : ℚ)*d

private theorem below_half (d : ℚ) (hd : 0<d) (hd' : d<1/2)
    (j : Fin 13) (hj : j≠5) : diffOrd d 5 < diffOrd d j := by
  fin_cases j <;> norm_num [diffOrd,diffExponent,diffWeight] at * <;> linarith

private theorem above_half (d : ℚ) (hd : 1/2<d)
    (j : Fin 13) (hj : j≠0) : diffOrd d 0 < diffOrd d j := by
  fin_cases j <;> norm_num [diffOrd,diffExponent,diffWeight] at * <;> linarith

private theorem below_zero (d : ℚ) (hd : d<0)
    (j : Fin 13) (hj : j≠12) : diffOrd d 12 < diffOrd d j := by
  fin_cases j <;> norm_num [diffOrd,diffExponent,diffWeight] at * <;> linarith

private theorem no_unique_min {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : AddValuation K (WithTop ℚ)) (a : ι → K) (hs : ∑ i, a i=0)
    (i : ι) (hi : v (a i)≠⊤) (hm : ∀ j, j≠i → v (a i)<v (a j)) : False := by
  let S := (Finset.univ : Finset ι).erase i
  have hl : v (a i)<v (∑ j ∈ S, a j) :=
    v.map_lt_sum hi (fun j hj => hm j (Finset.mem_erase.mp hj).1)
  have hz : a i+(∑ j ∈ S, a j)=0 := (Finset.add_sum_erase _ a (Finset.mem_univ i)).trans hs
  have hh := v.map_add_eq_of_lt_left hl
  rw [hz,v.map_zero] at hh
  exact hi hh.symm

/-- The complete Newton polygon forces each distinct root difference to have
valuation zero or one half. This includes the exclusion of nonintegral
negative-valued root differences by the monic degree-thirty term. -/
theorem frey_three_distance_dichotomy {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℚ)) (h₃ : v (3:K)=1) (x y : ℤ)
    (hx : ¬3∣x) (hxy : ¬3∣x^5+y^3) (r s : K)
    (hr : freyAtThree (x:K) (y:K) r=0) (hs : freyAtThree (x:K) (y:K) s=0)
    (hne : s≠r) (d : ℚ) (hval : v(s-r)=(d:WithTop ℚ)) :
    d=0 ∨ d=1/2 := by
  let z := s-r
  let T := diffTerm x y z
  have hsum : ∑ i, T i=0 := (sum_diffTerm x y z).trans (frey_difference_of_roots _ _ _ _ hr hs hne)
  have hthree : v (3:K)=((1:ℚ):WithTop ℚ) := h₃
  have hz : v z=(d:WithTop ℚ) := hval
  have form (i : Fin 13) : v (T i) =
      ((diffOrd d i : ℚ):WithTop ℚ)+v (diffUnitPart x y i : K) := by
    change v ((3:K)^(diffWeight i)*z^(diffExponent i)*(diffUnitPart x y i:K))=_
    rw [v.map_mul,v.map_mul,v.map_pow,v.map_pow,hthree,hz,
      ← WithTop.coe_nsmul,← WithTop.coe_nsmul,← WithTop.coe_add]
    simp [diffOrd,nsmul_eq_mul]
  have bound (i : Fin 13) : ((diffOrd d i:ℚ):WithTop ℚ)≤v (T i) := by
    rw [form]
    simpa using add_le_add_left (int_val_nonneg v (diffUnitPart x y i)) ((diffOrd d i:ℚ):WithTop ℚ)
  have impossible (i : Fin 13) (hu : ¬3∣diffUnitPart x y i)
      (hstep : ∀ j, j≠i → diffOrd d i < diffOrd d j) : False := by
    have hi : v (T i)=((diffOrd d i:ℚ):WithTop ℚ) := by
      rw [form,three_unit_int_value v h₃ _ hu,add_zero]
    apply no_unique_min v T hsum i (by rw [hi]; exact WithTop.coe_ne_top)
    intro j hj
    rw [hi]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (hstep j hj)) (bound j)
  obtain ⟨h₀,h₅⟩ := endpoint_units x y hx hxy
  rcases lt_trichotomy d 0 with hneg|hzero|hpos
  · exact (impossible 12 (by norm_num [diffUnitPart]) (below_zero d hneg)).elim
  · exact Or.inl hzero
  · right
    rcases lt_trichotomy d (1/2) with h|h|h
    · exact (impossible 5 h₅ (below_half d hpos h)).elim
    · exact h
    · exact (impossible 0 h₀ (above_half d h)).elim

/-- For the signed Frey sextic and a valuation normalized by v(3)=1,
every *positive* distance valuation between distinct roots is exactly one half.
This proves the relative depth of the two cubic clusters from the explicit
root-difference polynomial, independent of a semistability classification. -/
theorem frey_three_positive_root_distance {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℚ)) (h₃ : v (3:K)=1) (x y : ℤ)
    (hx : ¬3∣x) (hxy : ¬3∣x^5+y^3) (r s : K)
    (hr : freyAtThree (x:K) (y:K) r=0) (hs : freyAtThree (x:K) (y:K) s=0)
    (hne : s≠r) (d : ℚ) (hd : 0<d) (hval : v(s-r)=(d:WithTop ℚ)) :
    d=1/2 := by
  rcases frey_three_distance_dichotomy v h₃ x y hx hxy r s hr hs hne d hval with h|h
  · linarith
  · exact h

/-- The nondivisibility hypothesis on the constant coefficient follows directly
from the registered signed equation and its assumption on Z. -/
theorem signed_three_positive_root_distance {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℚ)) (h₃ : v (3:K)=1) (x y z : ℤ) (p : ℕ)
    (hx : ¬3∣x) (hz : ¬3∣z) (he : x^5+y^3=z^p) (r s : K)
    (hr : freyAtThree (x:K) (y:K) r=0) (hs : freyAtThree (x:K) (y:K) s=0)
    (hne : s≠r) (d : ℚ) (hd : 0<d) (hval : v(s-r)=(d:WithTop ℚ)) :
    d=1/2 := by
  have hp : Prime (3:ℤ) := by norm_num
  apply frey_three_positive_root_distance v h₃ x y hx _ r s hr hs hne d hd hval
  rw [he]
  exact fun h => hz (hp.dvd_of_dvd_pow h)

/-- Form of the distance statement without choosing a finite rational lift.
Distinct roots guarantee finiteness of their valuation distance. -/
theorem frey_three_distance_values {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℚ)) (h₃ : v (3:K)=1) (x y : ℤ)
    (hx : ¬3∣x) (hxy : ¬3∣x^5+y^3) (r s : K)
    (hr : freyAtThree (x:K) (y:K) r=0) (hs : freyAtThree (x:K) (y:K) s=0)
    (hne : s≠r) : v(s-r)=0 ∨ v(s-r)=((1/2:ℚ):WithTop ℚ) := by
  have hf : v(s-r)≠⊤ := (v.ne_top_iff).mpr (sub_ne_zero.mpr hne)
  let d := (v(s-r)).untop hf
  have hd : (d:WithTop ℚ)=v(s-r) := WithTop.coe_untop _ _
  rcases frey_three_distance_dichotomy v h₃ x y hx hxy r s hr hs hne d hd.symm with h|h
  · left; rw [← hd,h,WithTop.coe_zero]
  · right; rw [← hd,h]

#print axioms frey_three_distance_values
#print axioms signed_three_positive_root_distance
#print axioms three_unit_int_value
#print axioms frey_three_positive_root_distance
end BealCM
