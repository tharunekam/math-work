import TwoValueIntervalCore
import TubeWitnessReal
import TubeInterpolation

open scoped BigOperators
namespace VegaTwoValues
open W113Vega13 VegaC00Primitive
open VegaCycleTubes.RealBridge (scaled scaled_mass form_scaled)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def parameter (k : Knot) : ℝ := (k.n:ℝ)/(k.d:ℝ)

def line (a : Classes) (t : ℝ) (i : Fin 13) : ℝ :=
  if bit a.left i.val then (1-t)/(count a.left:ℝ)
  else if bit a.right i.val then t/(count a.right:ℝ) else 0

private theorem capacity_scaled (a : Classes) (k : Knot) (ha : 0 < count a.left)
    (hb : 0 < count a.right) (hd : 0 < k.d) (hn : k.n ≤ k.d) (i : Fin 13) :
    scaled (units a k) (capacityNum a k) i = line a (parameter k) i := by
  have A : (count a.left:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have B : (count a.right:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have D : (k.d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  cases e : bit a.left i.val <;> cases f : bit a.right i.val <;>
    simp [scaled,units,capacityNum,line,parameter,e,f,Nat.cast_sub hn] <;>
    field_simp [A,B,D] <;> ring

private theorem line_interpolate (a : Classes) (l r u : ℝ) :
    VegaTube.mix u (line a l) (line a r)=line a ((1-u)*l+u*r) := by
  funext i
  cases e : bit a.left i.val <;> cases f : bit a.right i.val <;>
    simp [VegaTube.mix,line,e,f,div_eq_mul_inv] <;> ring

def knotHalf (a : Classes) (k : Knot) := scaled (units a k) (halfNum a k)

def cost (a : Classes) (l r : Knot) : ℝ :=
  VegaTransport.form FlatVega.graph (knotHalf a l) (knotHalf a r)/2

private theorem knot_fits (a : Classes) (k : Knot) (ha : 0 < count a.left)
    (hb : 0 < count a.right) (hd : 0 < k.d) (hn : k.n ≤ k.d) (h : Fits a k) :
    (∀ i,0 ≤ knotHalf a k i ∧ knotHalf a k i ≤ line a (parameter k) i) ∧
    (∑ i,knotHalf a k i)=1/2 := by
  have den : 0 < units a k := by unfold units; positivity
  have D : 0<(units a k:ℝ) := by exact_mod_cast den
  constructor
  · intro i
    rw [←capacity_scaled a k ha hb hd hn i]
    change 0 ≤ (halfNum a k i.val:ℝ)/(units a k:ℝ) ∧
      (halfNum a k i.val:ℝ)/(units a k:ℝ) ≤ (capacityNum a k i.val:ℝ)/(units a k:ℝ)
    exact ⟨div_nonneg (Nat.cast_nonneg _) D.le,
      div_le_div_of_nonneg_right (by exact_mod_cast h.2 i) D.le⟩
  · have mass : 2*(tabulateSum 13 (halfNum a k):ℝ)=(units a k:ℝ) := by exact_mod_cast h.1
    unfold knotHalf
    rw [scaled_mass]
    apply (div_eq_iff D.ne').mpr
    linarith only [mass]

private theorem weak_cost {a : Classes} {l r : Knot} (hl : 0 < units a l) (hr : 0 < units a r)
    (h : Weak a l r) : cost a l r ≤ 1/50 := by
  change 25*VegaCycleTubes.sparseMixed (halfNum a l) (halfNum a r) ≤ units a l*units a r at h
  have D : 0<(units a l:ℝ)*(units a r:ℝ) := mul_pos (by exact_mod_cast hl) (by exact_mod_cast hr)
  have integer : 25*(VegaCycleTubes.sparseMixed (halfNum a l) (halfNum a r):ℝ)
 ≤ (units a l:ℝ)*(units a r:ℝ) := by exact_mod_cast h
  unfold cost knotHalf
  rw [form_scaled]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (div_le_iff₀ D).mpr
  linarith only [integer]

private theorem strong_cost {a : Classes} {l r : Knot} (hl : 0 < units a l) (hr : 0 < units a r)
    (h : Strong a l r) : cost a l r ≤ 1/50-1/8800 := by
  change 176*VegaCycleTubes.sparseMixed (halfNum a l) (halfNum a r) ≤ 7*(units a l*units a r) at h
  have D : 0<(units a l:ℝ)*(units a r:ℝ) := mul_pos (by exact_mod_cast hl) (by exact_mod_cast hr)
  have integer : 176*(VegaCycleTubes.sparseMixed (halfNum a l) (halfNum a r):ℝ)
 ≤ 7*((units a l:ℝ)*(units a r:ℝ)) := by exact_mod_cast h
  unfold cost knotHalf
  rw [form_scaled]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (div_le_iff₀ D).mpr
  linarith only [integer]

/-- The internal endpoint or the mixed coefficient supplies the same deficit
in global line coordinates, including the one-segment and both boundary cases. -/
theorem bernstein_global_gap (l r t u L M R : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l ≤ r) (hu : 0 ≤ u) (hu' : u ≤ 1) (point : t=(1-u)*l+u*r)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (w₀ : L ≤ 1/50) (wₘ : M ≤ 1/50) (w₁ : R ≤ 1/50)
    (interior₀ : l=0 ∨ L ≤ 1/50-1/8800) (interior₁ : r=1 ∨ R ≤ 1/50-1/8800)
    (some : L ≤ 1/50-1/8800 ∨ M ≤ 1/50-1/8800 ∨ R ≤ 1/50-1/8800) :
    VegaTube.bernstein u L M R ≤ 1/50-(min t (1-t))^2/8800 := by
  let k := min t (1-t)
  have k0 : 0 ≤ k := le_min ht (sub_nonneg.mpr ht')
  have kᵗ : k ≤ t := min_le_left _ _
  have kᶜ : k ≤ 1-t := min_le_right _ _
  have khalf : k ≤ 1/2 := by rcases le_total t (1/2) with h|h <;> linarith only [h,kᵗ,kᶜ]
  have v : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have mid : 0 ≤ 2*u*(1-u) := mul_nonneg (mul_nonneg (by norm_num) hu) v
  have eL := mul_nonneg (sq_nonneg (1-u)) (sub_nonneg.mpr w₀)
  have eM := mul_nonneg mid (sub_nonneg.mpr wₘ)
  have eR := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr w₁)
  change VegaTube.bernstein u L M R ≤ 1/50-k^2/8800
  unfold VegaTube.bernstein
  have left (h : L ≤ 1/50-1/8800) (small : k ≤ 1-u) :
      (1-u)^2*L+2*u*(1-u)*M+u^2*R ≤ 1/50-k^2/8800 := by
    have fit := mul_nonneg (sub_nonneg.mpr small) (add_nonneg v k0)
    have strong := mul_nonneg (sq_nonneg (1-u)) (sub_nonneg.mpr h)
    nlinarith only [fit,strong,eM,eR]
  have right (h : R ≤ 1/50-1/8800) (small : k ≤ u) :
      (1-u)^2*L+2*u*(1-u)*M+u^2*R ≤ 1/50-k^2/8800 := by
    have fit := mul_nonneg (sub_nonneg.mpr small) (add_nonneg hu k0)
    have strong := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)
    nlinarith only [fit,strong,eL,eM]
  have crossing (h : M ≤ 1/50-1/8800) (x : k ≤ u) (y : k ≤ 1-u) :
      (1-u)^2*L+2*u*(1-u)*M+u^2*R ≤ 1/50-k^2/8800 := by
    have fit := mul_le_mul x y k0 hu
    have strong := mul_nonneg mid (sub_nonneg.mpr h)
    nlinarith only [fit,strong,eL,eR,mul_nonneg hu v]
  rcases interior₀ with l0|a <;> rcases interior₁ with r1|b
  · have tu : t=u := by rw [l0,r1] at point; linarith only [point]
    have x : k ≤ u := kᵗ.trans_eq tu
    have y : k ≤ 1-u := by simpa only [tu] using kᶜ
    rcases some with h|h|h
    · exact left h y
    · exact crossing h x y
    · exact right h x
  · apply right b
    rw [l0] at point
    nlinarith only [kᵗ,point,mul_nonneg hu (sub_nonneg.mpr hr)]
  · apply left a
    rw [r1] at point
    nlinarith only [kᶜ,point,mul_nonneg v hl]
  · rcases le_total u (1/2) with h|h
    · exact left a (by linarith only [h,khalf])
    · exact right b (by linarith only [h,khalf])

/-- An exact finite witness row yields an actual real half on the original
unflattened Vega graph for every parameter in the entire closed rational interval. -/
theorem original_interval (a : Classes) (l r : Knot) (row : Checked a l r)
    (t : ℝ) (left : parameter l ≤ t) (right : t ≤ parameter r) :
    ∃ s : Vertex → ℝ,
      (∀ v,0 ≤ s v ∧ s v ≤ line a t (FlatVega.flatten v)) ∧ (∑ v,s v)=1/2 ∧
      W113Vega13.AffineSelectors.energy Adj s/2 ≤ 1/50-(min t (1-t))^2/8800 := by
  obtain ⟨ha,hb,ld,rd,ln,rn,order,lf,rf,lw,mw,rw',ls,rs,some⟩ := row
  have lD : 0<(l.d:ℝ) := by exact_mod_cast ld
  have rD : 0<(r.d:ℝ) := by exact_mod_cast rd
  have interval : parameter l < parameter r := by
    unfold parameter
    apply (div_lt_div_iff₀ lD rD).mpr
    exact_mod_cast order
  have lp : 0 ≤ parameter l := div_nonneg (Nat.cast_nonneg _) lD.le
  have rp : parameter r ≤ 1 := by
    apply (div_le_one rD).mpr
    exact_mod_cast rn
  have lscale : 0 < units a l := by unfold units; positivity
  have rscale : 0 < units a r := by unfold units; positivity
  have L := knot_fits a l ha hb ld ln lf
  have R := knot_fits a r ha hb rd rn rf
  let u : ℝ := (t-parameter l)/(parameter r-parameter l)
  obtain ⟨h0,h1⟩ := VegaTube.interval_parameter interval left right
  have point : (1-u)*parameter l+u*parameter r=t := by
    dsimp [u]
    field_simp [(sub_pos.mpr interval).ne'] <;> ring
  have int0 : parameter l=0 ∨ cost a l l ≤ 1/50-1/8800 := by
    rcases ls with h|h
    · exact Or.inl (by simp [parameter,h])
    · exact Or.inr (strong_cost lscale lscale h)
  have int1 : parameter r=1 ∨ cost a r r ≤ 1/50-1/8800 := by
    rcases rs with h|h
    · exact Or.inl (by simp [parameter,h,rD.ne'])
    · exact Or.inr (strong_cost rscale rscale h)
  have positive : cost a l l ≤ 1/50-1/8800 ∨ cost a l r ≤ 1/50-1/8800 ∨ cost a r r ≤ 1/50-1/8800 := by
    rcases some with h|h|h
    · exact Or.inl (strong_cost lscale lscale h)
    · exact Or.inr (Or.inl (strong_cost lscale rscale h))
    · exact Or.inr (Or.inr (strong_cost rscale rscale h))
  have bound := bernstein_global_gap (parameter l) (parameter r) t u
    (cost a l l) (cost a l r) (cost a r r) lp rp interval.le h0 h1 point.symm
    (lp.trans left) (right.trans rp) (weak_cost lscale lscale lw)
    (weak_cost lscale rscale mw) (weak_cost rscale rscale rw') int0 int1 positive
  let s := VegaTube.mix u (knotHalf a l) (knotHalf a r)
  have weights : VegaTube.mix u (line a (parameter l)) (line a (parameter r))=line a t := by
    rw [line_interpolate,point]
  have box (i : Fin 13) : 0 ≤ s i ∧ s i ≤ line a t i := by
    have h := VegaTube.mix_box u h0 h1 _ _ _ _ L.1 R.1 i
    rw [weights] at h
    exact h
  have mass := VegaTube.mix_mass u (1/2) (knotHalf a l) (knotHalf a r) L.2 R.2
  have symm : Symmetric FlatVega.graph := by
    change ∀ i j : Fin 13, FlatVega.graph i j → FlatVega.graph j i
    decide +kernel
  have energy := VegaTube.mix_energy FlatVega.graph symm u (knotHalf a l) (knotHalf a r)
  refine ⟨fun v => s (FlatVega.flatten v),fun v => box (FlatVega.flatten v),
    (FlatVega.flatten.sum_comp s).trans mass,?_⟩
  rw [FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees s]
  change VegaTransport.form FlatVega.graph s s/2 ≤ _
  exact energy.le.trans bound

def Bound (a : Classes) (t : ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ v,0 ≤ s v ∧ s v ≤ line a t (FlatVega.flatten v)) ∧ (∑ v,s v)=1/2 ∧
    W113Vega13.AffineSelectors.energy Adj s/2 ≤ 1/50-(min t (1-t))^2/8800

/-- A numerically checked cover permits independent endpoint selectors in adjacent
intervals. Equality at a shared knot can be handled by its left interval. -/
theorem chain_sound {a : Classes} {ln ld rn rd : Nat} (h : Chain a ln ld rn rd) :
    ∀ t : ℝ, (ln:ℝ)/(ld:ℝ) ≤ t → t ≤ (rn:ℝ)/(rd:ℝ) → Bound a t := by
  induction h with
  | segment l r h =>
    intro t left right
    exact original_interval a l r h t left right
  | @glue ln ld mn md rn rd first last ihFirst ihLast =>
    intro t left right
    by_cases before : t ≤ (mn:ℝ)/(md:ℝ)
    · exact ihFirst t left before
    · exact ihLast t (le_of_not_ge before) right

/-- The public conclusion for each generated actual graph coloring. -/
theorem original_certified_line (a : Classes) (h : Chain a 0 1 1 1)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Bound a t :=
  chain_sound h t (by simpa using ht) (by simpa using ht')

theorem strict_on_open_line (a : Classes) (h : Chain a 0 1 1 1) (t : ℝ)
    (h0 : 0 < t) (h1 : t < 1) :
    ∃ s : Vertex → ℝ, (∀ v,0 ≤ s v ∧ s v ≤ line a t (FlatVega.flatten v)) ∧
      (∑ v,s v)=1/2 ∧ AffineSelectors.energy Adj s/2 < 1/50 := by
  obtain ⟨s,box,mass,bound⟩ := original_certified_line a h t h0.le h1.le
  refine ⟨s,box,mass,bound.trans_lt ?_⟩
  have positive : 0 < min t (1-t) := lt_min h0 (sub_pos.mpr h1)
  have d : 0<(min t (1-t))^2/8800 := by positivity
  linarith only [d]

def indicator (mask : Nat) (i : Fin 13) : ℝ := if bit mask i.val then 1 else 0

private theorem indicator_sum (mask : Nat) :
    (∑ i : Fin 13,indicator mask i)=(count mask:ℝ) := by
  let f := fun n : Nat => if bit mask n then 1 else 0
  have eq (i : Fin 13) : indicator mask i = scaled 1 f i := by
    cases h : bit mask i.val <;> simp [indicator,scaled,f,h]
  calc
    _ = ∑ i : Fin 13,scaled 1 f i := Finset.sum_congr rfl (fun i _ => eq i)
    _ = _ := by rw [scaled_mass]; simp [f,count,VegaCycleTubes.sum]

private theorem chain_sizes {a : Classes} {ln ld rn rd : Nat} (h : Chain a ln ld rn rd) :
    0 < count a.left ∧ 0 < count a.right := by
  induction h with
  | segment l r h => exact ⟨h.1,h.2.1⟩
  | glue f l ihF ihL => exact ihF

/-- Arbitrary real values on the two literal classes, including zero values at
the endpoints. Normalization identifies the global parameter as the mass of
the second class. -/
theorem original_two_values (a : Classes) (chain : Chain a 0 1 1 1)
    (apart : ∀ i : Fin 13, bit a.left i.val=true → bit a.right i.val=false)
    (w : Vertex → ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (total : (∑ v,w v)=1)
    (values : ∀ v, w v=α*indicator a.left (FlatVega.flatten v)+
      β*indicator a.right (FlatVega.flatten v)) :
    ∃ s : Vertex → ℝ, (∀ v,0 ≤ s v ∧ s v ≤ w v) ∧ (∑ v,s v)=1/2 ∧
      AffineSelectors.energy Adj s/2 ≤ 
        1/50-(min (β*(count a.right:ℝ)) (1-β*(count a.right:ℝ)))^2/8800 := by
  obtain ⟨ha,hb⟩ := chain_sizes chain
  have A : 0<(count a.left:ℝ) := by exact_mod_cast ha
  have B : 0<(count a.right:ℝ) := by exact_mod_cast hb
  have norm : α*(count a.left:ℝ)+β*(count a.right:ℝ)=1 := by
    calc
      _ = ∑ i : Fin 13,(α*indicator a.left i+β*indicator a.right i) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,indicator_sum,indicator_sum]
      _ = ∑ i : Fin 13,w (FlatVega.flatten.symm i) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Equiv.apply_symm_apply] using (values (FlatVega.flatten.symm i)).symm
      _ = 1 := (FlatVega.flatten.symm.sum_comp w).trans total
  let t := β*(count a.right:ℝ)
  have h0 : 0 ≤ t := mul_nonneg hβ B.le
  have h1 : t ≤ 1 := by dsimp [t]; linarith only [norm,mul_nonneg hα A.le]
  have vA : (1-t)/(count a.left:ℝ)=α := by
    apply (div_eq_iff A.ne').mpr
    dsimp [t]
    linarith only [norm]
  have vB : t/(count a.right:ℝ)=β := (div_eq_iff B.ne').mpr rfl
  have c (i : Fin 13) : line a t i=α*indicator a.left i+β*indicator a.right i := by
    cases l : bit a.left i.val with
    | false => cases r : bit a.right i.val <;> simp [line,indicator,l,r,vB]
    | true => simp [line,indicator,l,apart i l,vA]
  obtain ⟨s,box,mass,energy⟩ := original_certified_line a chain t h0 h1
  refine ⟨s,?_,mass,energy⟩
  intro v
  simpa only [c,← values v] using box v

end
end VegaTwoValues
#print axioms VegaTwoValues.bernstein_global_gap
#print axioms VegaTwoValues.original_interval
#print axioms VegaTwoValues.original_certified_line
#print axioms VegaTwoValues.original_two_values
