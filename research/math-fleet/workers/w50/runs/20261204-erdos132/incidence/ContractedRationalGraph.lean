import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

namespace Erdos132.ContractedRationalGraph

variable {p : ℕ} [Fact p.Prime]

def radius (D : ℚ) (x y : ℚ × ℚ) : ℚ := (x.1-y.1)^2+D*(x.2-y.2)^2

def IntegralSlope (p : ℕ) (x y : ℚ × ℚ) : Prop :=
  ∃ m : ℚ, padicNorm p m ≤ 1 ∧ x.2-y.2=m*(x.1-y.1)

private theorem small_coefficient {D m : ℚ} (hD : padicNorm p D<1) (hm : padicNorm p m≤1) :
    padicNorm p (D*m)<1 := by
  rw [padicNorm.mul]
  calc
    _ ≤ padicNorm p D*1 := mul_le_mul_of_nonneg_left hm (padicNorm.nonneg _)
    _ < _ := by simpa using hD

theorem radius_norm {D : ℚ} (hD : padicNorm p D<1) (x y : ℚ × ℚ) (slope : IntegralSlope p x y) :
    padicNorm p (radius D x y)=(padicNorm p (x.1-y.1))^2 := by
  obtain ⟨m,hm,eq⟩ := slope
  have tiny : padicNorm p (D*m^2)<1 := by
    rw [show D*m^2=D*m*m by ring]
    exact small_coefficient (small_coefficient hD hm) hm
  have unit : padicNorm p (1+D*m^2)=1 := by
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact ne_of_gt tiny),
      padicNorm.one,max_eq_left tiny.le]
  have form : radius D x y=(x.1-y.1)^2*(1+D*m^2) := by
    unfold radius
    rw [eq]
    ring
  rw [form,padicNorm.mul,unit,mul_one,pow_two,padicNorm.mul,pow_two]

private theorem vertical_le (x y : ℚ × ℚ) (slope : IntegralSlope p x y) :
    padicNorm p (x.2-y.2) ≤ padicNorm p (x.1-y.1) := by
  obtain ⟨m,hm,eq⟩ := slope
  rw [eq,padicNorm.mul]
  calc
    _ ≤ 1*padicNorm p (x.1-y.1) := mul_le_mul_of_nonneg_right hm (padicNorm.nonneg _)
    _ = _ := one_mul _

private theorem pair_sum_small {D : ℚ} (hD : padicNorm p D<1) (o x y : ℚ × ℚ)
    (eqr : radius D x o=radius D y o) (ne : x.1 ≠ y.1)
    (sx : IntegralSlope p x o) (sy : IntegralSlope p y o) (xy : IntegralSlope p x y)
    (s : ℚ) (hs : 0<s) (ex : padicNorm p (x.1-o.1)=s) (ey : padicNorm p (y.1-o.1)=s) :
    padicNorm p ((x.1-o.1)+(y.1-o.1))<s := by
  obtain ⟨m,hm,eq⟩ := xy
  have raw : (x.1-y.1)*(((x.1-o.1)+(y.1-o.1))+D*m*((x.2-o.2)+(y.2-o.2)))=0 := by
    unfold radius at eqr
    linear_combination eqr-D*((x.2-o.2)+(y.2-o.2))*eq
  have h := (mul_eq_zero.mp raw).resolve_left (sub_ne_zero.mpr ne)
  have id : (x.1-o.1)+(y.1-o.1)=-(D*m*((x.2-o.2)+(y.2-o.2))) := by linarith
  have bound : padicNorm p ((x.2-o.2)+(y.2-o.2))≤s :=
    padicNorm.nonarchimedean.trans (max_le ((vertical_le x o sx).trans ex.le)
      ((vertical_le y o sy).trans ey.le))
  rw [id,padicNorm.neg,padicNorm.mul]
  calc
    _ ≤ padicNorm p (D*m)*s := mul_le_mul_of_nonneg_left bound (padicNorm.nonneg _)
    _ < 1*s := mul_lt_mul_of_pos_right (small_coefficient hD hm) hs
    _ = s := one_mul _

/-- An odd prime sees all equal-radius horizontal displacements in opposite
residue classes pairwise. There are at most two such neighbors. No restriction
on the parity of the second coefficient's valuation is needed. -/
theorem three_impossible (hp : 2<p) {D : ℚ} (hD : padicNorm p D<1) (o a b c : ℚ × ℚ)
    (na : a.1 ≠ o.1) (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1)
    (sa : IntegralSlope p a o) (sb : IntegralSlope p b o) (sc : IntegralSlope p c o)
    (sab : IntegralSlope p a b) (sac : IntegralSlope p a c) (sbc : IntegralSlope p b c)
    (rb : radius D a o=radius D b o) (rc : radius D a o=radius D c o) : False := by
  let s := padicNorm p (a.1-o.1)
  have pos : 0<s := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (sub_ne_zero.mpr na)))
  have same (x : ℚ × ℚ) (sx : IntegralSlope p x o) (rx : radius D a o=radius D x o) :
      padicNorm p (x.1-o.1)=s := by
    have eq := congrArg (padicNorm p) rx
    rw [radius_norm hD a o sa,radius_norm hD x o sx] at eq
    exact (sq_eq_sq₀ (padicNorm.nonneg _) (padicNorm.nonneg _)).mp eq.symm
  have eb := same b sb rb
  have ec := same c sc rc
  have smallAB := pair_sum_small hD o a b rb ab sa sb sab s pos rfl eb
  have smallAC := pair_sum_small hD o a c rc ac sa sc sac s pos rfl ec
  have smallBC := pair_sum_small hD o b c (rb.symm.trans rc) bc sb sc sbc s pos eb ec
  have close := padicNorm.sub.trans_lt (max_lt
    (padicNorm.nonarchimedean.trans_lt (max_lt smallAB smallAC)) smallBC)
  have eq : (a.1-o.1+(b.1-o.1))+(a.1-o.1+(c.1-o.1))-((b.1-o.1)+(c.1-o.1))=2*(a.1-o.1) := by ring
  have n2 : padicNorm p (2 : ℚ)=1 := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr (by
    intro dvd
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) dvd))
  rw [eq,padicNorm.mul,n2,one_mul] at close
  exact (lt_irrefl s) close

end Erdos132.ContractedRationalGraph

#print axioms Erdos132.ContractedRationalGraph.radius_norm
#print axioms Erdos132.ContractedRationalGraph.three_impossible
