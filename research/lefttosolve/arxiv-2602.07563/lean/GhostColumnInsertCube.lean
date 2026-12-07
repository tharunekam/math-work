import GhostColumnMeasure
import GhostStatisticLimit

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnInsertCube
open WastlundGhostVolume WastlundGhostColumnMeasure WastlundGhostStatisticLimit

variable {C : Type*} [Fintype C] [DecidableEq C]

def idxFun (S : Finset C) (b : C) : S ⊕ Unit → ↥(insert b S)
  | .inl i => ⟨i.val,Finset.mem_insert_of_mem i.property⟩
  | .inr _ => ⟨b,Finset.mem_insert_self _ _⟩

def idx (S : Finset C) (b : C) (hb : b∉S) : S ⊕ Unit ≃ ↥(insert b S) :=
  Equiv.ofBijective (idxFun S b) (by
    constructor
    · rintro (i|i) (j|j) he
      · have h : i.val=j.val := congrArg (fun q : ↥(insert b S) => q.val) he
        exact congrArg Sum.inl (Subtype.ext h)
      · have h : i.val=b := congrArg (fun q : ↥(insert b S) => q.val) he
        exact (hb (h ▸ i.property)).elim
      · have h : b=j.val := congrArg (fun q : ↥(insert b S) => q.val) he
        exact (hb (h.symm ▸ j.property)).elim
      · cases i; cases j; rfl
    · rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · exact ⟨.inr (),rfl⟩
      · exact ⟨.inl ⟨j,hs⟩,rfl⟩)

def join (S : Finset C) (b : C) (hb : b∉S) :
    ((S → ℝ) × ℝ) ≃ᵐ (↥(insert b S) → ℝ) :=
  (((MeasurableEquiv.refl (S → ℝ)).prodCongr (MeasurableEquiv.funUnique Unit ℝ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : S ⊕ Unit => ℝ)).symm).trans (coord (idx S b hb))

theorem atOld (S : Finset C) (b : C) (hb : b∉S) (v : S → ℝ) (t : ℝ) (i : S) :
    join S b hb (v,t) ⟨i.val,Finset.mem_insert_of_mem i.property⟩ = v i :=
  evalCoord (idx S b hb) _ (Sum.inl i)

theorem atNew (S : Finset C) (b : C) (hb : b∉S) (v : S → ℝ) (t : ℝ) :
    join S b hb (v,t) ⟨b,Finset.mem_insert_self _ _⟩ = t :=
  evalCoord (idx S b hb) _ (Sum.inr ())

theorem fillJoin (S : Finset C) (b : C) (hb : b∉S) (B : ℝ) (v : S → ℝ) (t : ℝ) :
    fill (insert b S) B (join S b hb (v,t)) = Function.update (fill S B v) b t := by
  funext j
  by_cases he : j=b
  · subst j
    simp only [fill,Finset.mem_insert_self,dif_pos,Function.update_self]
    exact atNew S b hb v t
  · rw [Function.update_of_ne he]
    by_cases hj : j∈S
    · simp only [fill,dif_pos hj,dif_pos (Finset.mem_insert_of_mem hj)]
      exact atOld S b hb v t ⟨j,hj⟩
    · have hn : j∉insert b S := by simpa only [Finset.mem_insert,not_or] using And.intro he hj
      simp [fill,hn,hj]

theorem preserves (S : Finset C) (b : C) (hb : b∉S) :
    MeasurePreserving (join S b hb) volume volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure (S → ℝ))).prod
    (MeasurePreserving.symm (MeasurableEquiv.funUnique Unit ℝ) (volume_preserving_funUnique Unit ℝ))
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : S ⊕ Unit => ℝ)
  have h₃ := volume_measurePreserving_piCongrLeft (fun _ : ↥(insert b S) => ℝ) (idx S b hb)
  exact h₃.comp (h₂.comp h₁)

theorem preimageCube (S : Finset C) (b : C) (hb : b∉S) (B : ℝ) :
    (join S b hb) ⁻¹' cube (↥(insert b S)) B = cube (↥S) B ×ˢ Icc 0 B := by
  ext p
  rcases p with ⟨v,t⟩
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨hl,hu⟩
    have lo (i : S) : 0 ≤ v i := by
      rw [←atOld S b hb v t i]
      exact hl _
    have up (i : S) : v i ≤ B := by
      rw [←atOld S b hb v t i]
      exact hu _
    have lot : 0 ≤ t := by rw [←atNew S b hb v t]; exact hl _
    have upt : t ≤ B := by rw [←atNew S b hb v t]; exact hu _
    exact ⟨⟨lo,up⟩,lot,upt⟩
  · rintro ⟨⟨hl,hu⟩,⟨ht,hT⟩⟩
    constructor
    · rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · simpa only [atNew] using ht
      · exact (atOld S b hb v t ⟨j,hs⟩).symm ▸ hl _
    · rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · simpa only [atNew] using hT
      · exact (atOld S b hb v t ⟨j,hs⟩).symm ▸ hu _

theorem insertion (S : Finset C) (b : C) (hb : b∉S) (B : ℝ) (hB : 0 ≤ B)
    (Y : (↥(insert b S) → ℝ) → ℂ) (hi : IntegrableOn Y (cube (↥(insert b S)) B)) :
    (∫ y in cube (↥(insert b S)) B, Y y) =
    ∫ v in cube (↥S) B, ∫ t in (0:ℝ)..B, Y (join S b hb (v,t)) := by
  let e := join S b hb
  have h := (preserves S b hb).restrict_preimage (measurableSet_Icc :
      MeasurableSet (cube (↥(insert b S)) B))
  rw [preimageCube] at h
  change MeasurePreserving e (((volume : Measure (S → ℝ)).prod (volume : Measure ℝ)).restrict
    (cube (↥S) B ×ˢ Icc 0 B)) (volume.restrict (cube (↥(insert b S)) B)) at h
  rw [←Measure.prod_restrict] at h
  have hcomp := (h.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [← h.integral_comp' Y, integral_prod (fun p => Y (e p)) hcomp]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change (∫ t in Icc (0:ℝ) B, Y (e (v,t))) = ∫ t in (0:ℝ)..B, Y (e (v,t))
  rw [intervalIntegral.integral_of_le hB,integral_Icc_eq_integral_Ioc]

end WastlundGhostColumnInsertCube

#print axioms WastlundGhostColumnInsertCube.insertion
#print axioms WastlundGhostColumnInsertCube.fillJoin
