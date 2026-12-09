import W57TriangleFreeTranslationBarrier
import W57CrossSector

/-! Lifting unit paths in each part of a labeled cut to its cross displacements. -/

open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- Connectivity of the exact unit graph induced on these labels. -/
def UnitConnectedOn (P : ι → ℂ) (S : Finset ι) : Prop :=
  ∀ x y : ↥S, Relation.ReflTransGen (fun a b : ↥S => dist (P a.val) (P b.val) = 1) x y

private theorem map_unit_path {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hf _ _ hstep)

/-- Move the first endpoint along its unit path and then move the second endpoint
along its own path. Each induced change of the difference vector has length one. -/
theorem stepConnected_crossCenters {P : ι → ℂ} (S : Finset ι)
    (hS : UnitConnectedOn P S) (hU : UnitConnectedOn P Sᶜ) :
    W57.CrossSector.StepConnected (crossCenters P S) := by
  classical
  let f (a : ↥S) (b : ↥(Sᶜ)) : ↥(crossCenters P S) :=
    ⟨P b.val-P a.val,mem_crossCenters.mpr
      ⟨a.val,a.property,b.val,Finset.mem_compl.mp b.property,rfl⟩⟩
  let near (u v : ↥(crossCenters P S)) := dist u.val v.val ≤ 1
  have left (a a' : ↥S) (b : ↥(Sᶜ)) :
      Relation.ReflTransGen near (f a b) (f a' b) := by
    apply map_unit_path (fun z => f z b) _ (hS a a')
    intro x y hxy
    change dist (P b.val-P x.val) (P b.val-P y.val) ≤ 1
    have he : dist (P b.val-P x.val) (P b.val-P y.val) = dist (P x.val) (P y.val) := by
      rw [dist_eq_norm,dist_eq_norm,show P b.val-P x.val-(P b.val-P y.val) = -(P x.val-P y.val) by abel,norm_neg]
    exact he.le.trans hxy.le
  have right (a : ↥S) (b b' : ↥(Sᶜ)) :
      Relation.ReflTransGen near (f a b) (f a b') := by
    apply map_unit_path (fun z => f a z) _ (hU b b')
    intro x y hxy
    change dist (P x.val-P a.val) (P y.val-P a.val) ≤ 1
    have he : dist (P x.val-P a.val) (P y.val-P a.val) = dist (P x.val) (P y.val) := by
      rw [dist_eq_norm,dist_eq_norm,show P x.val-P a.val-(P y.val-P a.val) = P x.val-P y.val by abel]
    exact he.le.trans hxy.le
  intro c d
  obtain ⟨i,hi,j,hj,he⟩ := mem_crossCenters.mp c.property
  obtain ⟨k,hk,l,hl,hf⟩ := mem_crossCenters.mp d.property
  let a : ↥S := ⟨i,hi⟩
  let a' : ↥S := ⟨k,hk⟩
  let b : ↥(Sᶜ) := ⟨j,Finset.mem_compl.mpr hj⟩
  let b' : ↥(Sᶜ) := ⟨l,Finset.mem_compl.mpr hl⟩
  have hc : f a b = c := Subtype.ext he
  have hd : f a' b' = d := Subtype.ext hf
  rw [← hc,← hd]
  exact (left a a' b).trans (right a' b b')

/-- With both unit graphs connected, the squared diameter obstruction excludes
a 120° cone of cross directions in coordinates aligned with the proposed bisector. -/
theorem no_sector_of_unitConnected_cut {P : ι → ℂ} (S : Finset ι) {D : ℝ}
    (hF : Feasible P D) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (hSne : S.Nonempty) (hUne : Sᶜ.Nonempty)
    (hS : UnitConnectedOn P S) (hU : UnitConnectedOn P Sᶜ)
    (hgap : ∀ c ∈ crossCenters P S, ∃ d ∈ crossCenters P S, D^2+‖c‖ ≤ dist c d ^ 2) :
    ¬ ∀ c ∈ crossCenters P S, ‖c‖ ≤ 2*c.re := by
  obtain ⟨a,ha⟩ := hSne
  obtain ⟨b,hb⟩ := hUne
  apply W57.CrossSector.not_in_sector_one_twenty
    (show (crossCenters P S).Nonempty from
      ⟨P b-P a,mem_crossCenters.mpr ⟨a,ha,b,Finset.mem_compl.mp hb,rfl⟩⟩)
    (stepConnected_crossCenters S hS hU) _ hgap
  intro c hc
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_crossCenters.mp hc
  have hf := hF i j (fun he => hj (he ▸ hi))
  have he : ‖P j-P i‖ = dist (P i) (P j) := (dist_eq_norm _ _).symm.trans (dist_comm _ _)
  rw [he]
  exact ⟨lt_of_le_of_ne hf.1 (Ne.symm (hcut i hi j hj)),hf.2⟩

/-- A relatively maximal triangle-free representative supplies the squared inequality
for every union of its unit components. -/
theorem triangleFreeMaximal_no_sector_of_two_components {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) (S : Finset ι)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (hSne : S.Nonempty) (hUne : Sᶜ.Nonempty)
    (hS : UnitConnectedOn P S) (hU : UnitConnectedOn P Sᶜ) :
    ¬ ∀ c ∈ crossCenters P S, ‖c‖ ≤ 2*c.re := by
  apply no_sector_of_unitConnected_cut S hM.1 hcut hSne hUne hS hU
  intro c hc
  obtain ⟨d,hd,hb,_⟩ := triangleFree_cross_margin hM S hcut hc
  exact ⟨d,hd,hb⟩

/-- The chosen representative retains all prescribed initial unit-edge vectors.
Every division into its two exact unit components obeys the angular obstruction. -/
theorem exists_two_component_obstruction {P : ι → ℂ} {D : ℝ}
    (hF : Feasible P D) (htri : NoUnitTriangle P) :
    ∃ Q, TriangleFreeMaximal Q D ∧ KeepsUnitVectors P Q ∧
      ∀ S : Finset ι, (∀ i ∈ S, ∀ j ∉ S, dist (Q i) (Q j) ≠ 1) →
        S.Nonempty → Sᶜ.Nonempty → UnitConnectedOn Q S → UnitConnectedOn Q Sᶜ →
        ¬ ∀ c ∈ crossCenters Q S, ‖c‖ ≤ 2*c.re := by
  obtain ⟨Q,hQ,hkeep⟩ := exists_triangleFreeMaximal hF htri
  exact ⟨Q,hQ,hkeep,triangleFreeMaximal_no_sector_of_two_components hQ⟩

#print axioms exists_two_component_obstruction
#print axioms stepConnected_crossCenters
#print axioms no_sector_of_unitConnected_cut

end W57.ActiveConnectivity
