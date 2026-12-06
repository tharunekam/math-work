import FleetHelpers.FiniteSinkVariance

noncomputable section
namespace FleetHelpers.AnomalousBlankBlock
open Finset FleetHelpers.TournamentPattern FleetHelpers.SinkOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Convert the fork-score and directed-pair identities into the exact gap
for three blank classes with a single directed pair inside the third class. -/
theorem gap_identity (x o : I → ℝ) (a b c u v D : ℝ)
    (unit : ∑ i,x i=1) (classes : a+b+c=1)
    (pairs : ∑ i,x i*o i=a*b+b*c+c*a+u*v)
    (score : D=1-(a^3+b^3+c^3)-3*(∑ i,x i*(o i)^2)+3*u*v*(2*c-u-v)) :
    5/9-D=3*((∑ i,x i*(o i-1/3)^2)+(a-1/3)*(b-1/3)*(c-1/3)+
      u*v*(2/3-2*c+u+v)) := by
  have pt (i : I) : x i*(o i-1/3)^2=x i*(o i)^2-(2/3)*(x i*o i)+(1/9)*x i := by ring
  simp only [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,pairs,unit] 
  rw [score,show c=1-a-b by linarith only [classes]]
  ring

/-- For an inner arc with endpoint masses u and v, this is the exact uniform
lower bound on its contribution when its block mass is 1/3+d. -/
theorem anomaly_floor (d u v : ℝ) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -(8/27)*d^3 ≤ u*v*(u+v-2*d) := by
  by_cases hs : 2*d ≤ u+v
  · nlinarith only [mul_nonneg (mul_nonneg hu hv) (sub_nonneg.mpr hs),pow_nonneg hd 3]
  · have s := mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ 2*d-u-v by linarith only [hs])
    have t := mul_nonneg (sq_nonneg (3*(u+v)-4*d))
      (show 0 ≤ 3*(u+v)+2*d by linarith only [hu,hv,hd])
    nlinarith only [s,t]

/-- Finite-size improvement over the integral variance bound in the heavy
anomalous-block sector. The leftover margin is d³/1728. -/
theorem heavy_polynomial (d q : ℝ) (hq : d/2 ≤ q) :
    (19/64)*d^3 ≤ (3/8)*q^3+d*q*(d-q) := by
  have ht := sub_nonneg.mpr hq
  have h := mul_nonneg ht (sq_nonneg (9*d-7*(q-d/2)))
  have k := mul_nonneg ht (sq_nonneg (q-d/2))
  nlinarith only [h,k]

theorem light (a b c u v V D : ℝ) (mass : a+b+c=1) (hc : c ≤ 1/3)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (variance : (3/8)*(1/3-c)^3 ≤ V)
    (gap : 5/9-D=3*(V+(a-1/3)*(b-1/3)*(c-1/3)+u*v*(2/3-2*c+u+v))) :
    D ≤ 5/9 := by
  have h := mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hc)
  have k := mul_nonneg (mul_nonneg hu hv)
    (show 0 ≤ 2/3-2*c+u+v by linarith only [hc,hu,hv])
  have eq : (a-1/3)*(b-1/3)*(c-1/3) =
      ((a-b)^2*(1/3-c)-(1/3-c)^3)/4 := by
    rw [show c=1-a-b by linarith only [mass]]
    ring
  rw [eq] at gap
  nlinarith only [variance,h,k,gap,pow_nonneg (sub_nonneg.mpr hc) 3]

theorem heavy (a b c u v V D : ℝ) (mass : a+b+c=1) (hc : 1/3 ≤ c)
    (hb : b ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (variance : (3/8)*(1/3-b)^3 ≤ V)
    (gap : 5/9-D=3*(V+(a-1/3)*(b-1/3)*(c-1/3)+u*v*(2/3-2*c+u+v))) :
    (c-1/3)^3/576 ≤ 5/9-D := by
  have d := sub_nonneg.mpr hc
  have h := heavy_polynomial (c-1/3) (1/3-b) (by linarith only [mass,hb])
  have e := anomaly_floor (c-1/3) u v d hu hv
  have eq : (a-1/3)*(b-1/3)*(c-1/3) = (c-1/3)*(1/3-b)*((c-1/3)-(1/3-b)) := by
    rw [show a=1-b-c by linarith only [mass]]
    ring
  rw [eq] at gap
  nlinarith only [h,e,variance,gap]

/-- The heavier complete block is labelled a. An acyclic order on its union
with the anomalous block is needed only when that anomalous block is heavy. -/
theorem ordered_upper_eleven (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i,0 ≤ x i)
    (total : ∑ i,x i=1) (irr : ∀ i,¬r i i) (a b c u v D : ℝ)
    (mass : a+b+c=1) (hb : b ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (pair : ∃ L : List I,L.Nodup ∧ Reverse r L ∧ L.length ≤ 11 ∧ weight x L.toFinset=a+b)
    (heavyPair : 1/3 < c → ∃ L : List I,L.Nodup ∧ Reverse r L ∧ L.length ≤ 11 ∧ weight x L.toFinset=a+c)
    (gap : 5/9-D=3*((∑ i,x i*(outMass r x i-1/3)^2)+(a-1/3)*(b-1/3)*(c-1/3)+
      u*v*(2/3-2*c+u+v))) : D ≤ 5/9 := by
  by_cases hc : c ≤ 1/3
  · obtain ⟨L,hL,hO,hS,hM⟩ := pair
    apply light a b c u v _ D mass hc hu hv _ gap
    exact FiniteSinkVariance.variance_eleven r x xn total irr L hL hO hS _ (by linarith only [hc])
      (by linarith only [mass,hM])
  · have hc' := lt_of_not_ge hc
    obtain ⟨L,hL,hO,hS,hM⟩ := heavyPair hc'
    have variance := FiniteSinkVariance.variance_eleven r x xn total irr L hL hO hS (1/3-b)
      (by linarith only [hc',mass,hb]) (by linarith only [mass,hM])
    have k := heavy a b c u v _ D mass hc'.le hb hu hv variance gap
    nlinarith only [k,pow_nonneg (sub_nonneg.mpr hc'.le) 3]

theorem ordered_upper (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i,0 ≤ x i)
    (total : ∑ i,x i=1) (irr : ∀ i,¬r i i) (a b c u v D : ℝ)
    (mass : a+b+c=1) (hb : b ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (pair : ∃ L : List I,L.Nodup ∧ Reverse r L ∧ L.length ≤ 10 ∧ weight x L.toFinset=a+b)
    (heavyPair : 1/3 < c → ∃ L : List I,L.Nodup ∧ Reverse r L ∧ L.length ≤ 10 ∧ weight x L.toFinset=a+c)
    (gap : 5/9-D=3*((∑ i,x i*(outMass r x i-1/3)^2)+(a-1/3)*(b-1/3)*(c-1/3)+
      u*v*(2/3-2*c+u+v))) : D ≤ 5/9 := by
  apply ordered_upper_eleven r x xn total irr a b c u v D mass hb hu hv _ _ gap
  · obtain ⟨L,nod,reverse,size,w⟩ := pair
    exact ⟨L,nod,reverse,by omega,w⟩
  · intro hi
    obtain ⟨L,nod,reverse,size,w⟩ := heavyPair hi
    exact ⟨L,nod,reverse,by omega,w⟩

end FleetHelpers.AnomalousBlankBlock
