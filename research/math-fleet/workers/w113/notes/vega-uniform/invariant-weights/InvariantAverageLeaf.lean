import InvariantLeafCoordinates

namespace VegaInvariantSubdivision.Leaf
open VegaInvariantSubdivision VegaInvariantSubdivision.Real VegaInvariantPolicies W113Vega13

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

/-- The simplex and the four pivot-box inequalities, at a common positive scale. -/
private structure AverageCone (z a b c d : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  d_nonneg : 0 ≤ d
  total : 4*a+4*b+c+4*d=z
  first_full : 2*(c+3*d)≤z
  first_pivot : z≤2*(c+4*d)
  second_full : 2*(a+2*b+2*d)≤z
  second_pivot : z≤2*(a+3*b+2*d)

private theorem cone_scale {z a b c d k : ℝ} (hk : 0≤k) (h : AverageCone z a b c d) :
    AverageCone (k*z) (k*a) (k*b) (k*c) (k*d) := by
  refine ⟨mul_nonneg hk h.a_nonneg, mul_nonneg hk h.b_nonneg,
    mul_nonneg hk h.c_nonneg, mul_nonneg hk h.d_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination k*h.total
  · nlinarith only [mul_nonneg hk (sub_nonneg.mpr h.first_full)]
  · nlinarith only [mul_nonneg hk (sub_nonneg.mpr h.first_pivot)]
  · nlinarith only [mul_nonneg hk (sub_nonneg.mpr h.second_full)]
  · nlinarith only [mul_nonneg hk (sub_nonneg.mpr h.second_pivot)]

private theorem cone_add {z a b c d Z A B C D : ℝ}
    (h : AverageCone z a b c d) (g : AverageCone Z A B C D) :
    AverageCone (z+Z) (a+A) (b+B) (c+C) (d+D) := by
  refine ⟨add_nonneg h.a_nonneg g.a_nonneg, add_nonneg h.b_nonneg g.b_nonneg,
    add_nonneg h.c_nonneg g.c_nonneg, add_nonneg h.d_nonneg g.d_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h.total,g.total]
  · linarith only [h.first_full,g.first_full]
  · linarith only [h.first_pivot,g.first_pivot]
  · linarith only [h.second_full,g.second_full]
  · linarith only [h.second_pivot,g.second_pivot]

private theorem first_mask (v : Mass) :
    VegaInvariantSubdivision.mass v 368=v.c+3*v.d := by
  change 0+0+0+0+0+v.c+v.d+v.d+0+v.d+0+0+0+0=v.c+3*v.d
  omega

private theorem second_mask (v : Mass) :
    VegaInvariantSubdivision.mass v 428=v.a+2*v.b+2*v.d := by
  change 0+0+0+v.b+v.a+0+v.d+0+v.b+v.d+0+0+0+0=v.a+2*v.b+2*v.d
  omega

private theorem corner_average (c : Cell) (wf : WellFormed c)
    (valid : verify c .average=true) (j : Fin 4) :
    AverageCone (c.den:ℝ) (entry (corner c j) 0) (entry (corner c j) 1)
      (entry (corner c j) 2) (entry (corner c j) 3) := by
  let v := corner c j
  obtain ⟨pf,qf⟩ := split_both valid
  have hp : fits v c.den 368 9=true := every_value (split_both pf).2 j.val j.isLt
  have hq : fits v c.den 428 10=true := every_value (split_both qf).2 j.val j.isLt
  obtain ⟨pl,pu⟩ := fit_bounds hp
  obtain ⟨ql,qu⟩ := fit_bounds hq
  rw [first_mask] at pl pu
  rw [second_mask] at ql qu
  change c.den ≤ 2*(v.c+3*v.d)+2*v.d at pu
  change c.den ≤ 2*(v.a+2*v.b+2*v.d)+2*v.b at qu
  have pt : c.den ≤ 2*(v.c+4*v.d) := by omega
  have qt : c.den ≤ 2*(v.a+3*v.b+2*v.d) := by omega
  have wn : 4*v.a+4*v.b+v.c+4*v.d=c.den := wf.2 j.val
  change AverageCone (c.den:ℝ) (v.a:ℝ) (v.b:ℝ) (v.c:ℝ) (v.d:ℝ)
  constructor
  · positivity
  · positivity
  · positivity
  · positivity
  · exact_mod_cast wn
  · exact_mod_cast pl
  · exact_mod_cast pt
  · exact_mod_cast ql
  · exact_mod_cast qt

private theorem interior_average (c : Cell) (wf : WellFormed c)
    (valid : verify c .average=true) (w : Fin 4 → ℝ) (inside : Contains c w) :
    AverageCone 1 (w 0) (w 1) (w 2) (w 3) := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hs,coords⟩ := inside
  have summed := cone_add (cone_add (cone_add
    (cone_scale ha (corner_average c wf valid 0))
    (cone_scale hb (corner_average c wf valid 1)))
    (cone_scale he (corner_average c wf valid 2)))
    (cone_scale hf (corner_average c wf valid 3))
  have den : a*(c.den:ℝ)+b*(c.den:ℝ)+e*(c.den:ℝ)+f*(c.den:ℝ)=(c.den:ℝ) := by
    linear_combination (c.den:ℝ)*hs
  have whole : AverageCone (c.den:ℝ) ((c.den:ℝ)*w 0) ((c.den:ℝ)*w 1)
      ((c.den:ℝ)*w 2) ((c.den:ℝ)*w 3) := by
    rw [coords 0, coords 1, coords 2, coords 3, ← den]
    exact summed
  have pd : 0<(c.den:ℝ) := by exact_mod_cast wf.1
  have scaled := cone_scale (inv_nonneg.mpr pd.le) whole
  simpa [← mul_assoc,pd.ne'] using scaled

/-- Every point of a registered average tetrahedron admits one of the two
literal original half selectors. The equality alternative retains the full
three real constraints needed by the original extremizer classification. -/
theorem average_original (c : Cell) (wf : WellFormed c) (valid : verify c .average=true)
    (w : Fin 4 → ℝ) (inside : Contains c w) :
    (∃ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s ∧
      W113Vega13.AffineSelectors.energy Adj s/2 ≤ 3/160-(6/5)*(w 3-1/8)^2) ∧
    ((∀ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s →
      3/160 ≤ W113Vega13.AffineSelectors.energy Adj s/2) →
      w 3=1/8 ∧ w 2=1/10 ∧ w 0+w 1=1/10) := by
  have h := interior_average c wf valid w inside
  have p : 0≤residualP (w 2) (w 3) ∧ residualP (w 2) (w 3)≤w 3 := by
    unfold residualP
    constructor <;> linarith only [h.first_full,h.first_pivot]
  have q : 0≤residualQ (w 0) (w 1) (w 3) ∧ residualQ (w 0) (w 1) (w 3)≤w 1 := by
    unfold residualQ
    constructor <;> linarith only [h.second_full,h.second_pivot]
  exact original_upper_and_equality (w 0) (w 1) (w 2) (w 3)
    h.a_nonneg h.b_nonneg h.c_nonneg h.d_nonneg h.total p q

/-- At any possible equality point of this leaf the normalized parameter
lies in the full feasible interval of the mask-3417 competitor. -/
theorem average_line_parameter (c : Cell) (wf : WellFormed c) (valid : verify c .average=true)
    (w : Fin 4 → ℝ) (inside : Contains c w)
    (lower : ∀ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s →
      3/160 ≤ W113Vega13.AffineSelectors.energy Adj s/2) :
    0≤10*w 0 ∧ 10*w 0≤1/4 ∧ onOriginal (cap w)=lineCapacity (10*w 0) := by
  have h := interior_average c wf valid w inside
  obtain ⟨d,cw,ab⟩ := (average_original c wf valid w inside).2 lower
  refine ⟨by linarith only [h.a_nonneg], by linarith only [h.second_pivot,d,ab], ?_⟩
  unfold cap lineCapacity
  rw [show 10*w 0/10=w 0 by ring, show (1-10*w 0)/10=w 1 by linarith only [ab],cw,d]

end
end VegaInvariantSubdivision.Leaf

#print axioms VegaInvariantSubdivision.Leaf.average_original
#print axioms VegaInvariantSubdivision.Leaf.average_line_parameter
