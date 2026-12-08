import OriginalThreeSiteMultiaffineReduction
import UniformOriginalAnchorThreshold

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial

/-- All local affine laws are justified on the same original context,
even when some other marks in the physical box were deleted. -/
theorem positive_model_from_original_context_vectors {p L n : ℕ} [Fact p.Prime]
    (A : Fin n→Finset (ZMod p)) (cell : Fin n→Fin L→ZMod p)
    (g : (Fin n→ZMod p)→ZMod p) (marks : Finset (Fin n→Fin L))
    (actual : ∀ w∈marks, ∀ i, cell i (w i)∈A i)
    (offset slope : Fin n→(∀ j, A j)→ZMod p) (c : Fin L→ZMod p) (inject : Function.Injective c)
    (rows : ∀ i (z : Fin L), cell i z∈A i → ∀ u : ∀ j, A j,
      g (Function.update (fun j => (u j).val) i (cell i z))=offset i u+c z*slope i u)
    {d : ℝ} (positive : 0<d) (mass : d*(Fintype.card (Fin n→Fin L):ℝ)≤marks.card)
    (lp : 0<L) (threshold : originalAnchorThreshold d n≤L) :
    ∃ (P : MvPolynomial (Fin n) (ZMod p)) (T : Finset (Fin n→Fin L)), T⊆marks ∧
      (∀ i, P.degreeOf i≤1) ∧ trueAnchorDensity d n*(Fintype.card (Fin n→Fin L):ℝ)≤T.card ∧
      ∀ w∈T, MvPolynomial.eval (fun i => c (w i)) P=g (fun i => cell i (w i)) := by
  classical
  let axes := List.ofFn (fun i : Fin n => i)
  have length : axes.length=n := List.length_ofFn
  obtain ⟨labels,shape,distinct,T,keep,cert⟩ := common_true_original_anchor_cube axes marks positive lp mass
    (fun k hk => original_anchor_threshold_room positive threshold k (length ▸ hk))
  have cover (i : Fin n) : i∈labels.map Prod.fst := by
    rw [shape]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have separate : (labels.map Prod.fst).Nodup := by
    rw [shape]
    exact List.nodup_ofFn_ofInjective Function.injective_id
  let original (w : Fin n→Fin L) := g (fun i => cell i (w i))
  have line (i : Fin n) (u : Fin n→Fin L) (hu : u∈marks) :
      ∃ a b : ZMod p, ∀ z : Fin L, Function.update u i z∈marks →
        original (Function.update u i z)=a+c z*b := by
    let context (j : Fin n) : A j := ⟨cell j (u j),actual u hu j⟩
    refine ⟨offset i context,slope i context,?_⟩
    intro z hz
    have inside : cell i z∈A i := by simpa only [Function.update_self] using actual _ hz i
    have map : (fun j => cell j (Function.update u i z j))=
        Function.update (fun j => (context j).val) i (cell i z) := by
      funext j
      by_cases h : j=i
      · subst j
        simp
      · simp only [Function.update_of_ne h,context]
    dsimp only [original]
    rw [map]
    exact rows i z inside context
  obtain ⟨P,degree,agree⟩ := global_model_from_genuine_anchor_rows c original marks T labels
    (fun _ => ⟨0,lp⟩) cover separate (fun a ha h => distinct a ha (inject h)) cert (by
      intro a _ u hu hs ht
      obtain ⟨x,y,linear⟩ := line a.1 u hu
      have self : Function.update u a.1 (u a.1)=u := Function.update_eq_self _ _
      have start : original u=x+c (u a.1)*y := by
        simpa only [self] using linear (u a.1) (self.symm ▸ hu)
      rw [start,linear _ hs,linear _ ht]
      ring)
  exact ⟨P,T,fun _ hw => original_anchor_cube_mem labels (cert _ hw),degree,length ▸ keep,agree⟩

end E138Regularity.PhysicalProbeSampling
