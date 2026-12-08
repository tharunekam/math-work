import OriginalThreeSiteMultiaffineReduction
import UniformOriginalAnchorThreshold

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial

/-- The row parameters can vary between every actual context. Common
genuine anchors glue them on one positive family of original sites;
the surrounding box itself need not be fully marked. -/
theorem positive_local_model_of_row_affinity {K : Type*} [Field K] {n L : ℕ}
    (V : Finset (Fin n→Fin L)) (g : (Fin n→Fin L)→K) (c : Fin L→K)
    (ci : Function.Injective c)
    (rows : ∀ i (u : Fin n→Fin L), u∈V → ∃ a b : K, ∀ z : Fin L,
      Function.update u i z∈V → g (Function.update u i z)=a+c z*b)
    {d : ℝ} (dp : 0<d) (keep : d*(Fintype.card (Fin n→Fin L):ℝ)≤V.card)
    (lp : 0<L) (room : originalAnchorThreshold d n≤L) :
    ∃ (P : MvPolynomial (Fin n) K) (T : Finset (Fin n→Fin L)), T⊆V ∧
      (∀ i,P.degreeOf i≤1) ∧ trueAnchorDensity d n*(Fintype.card (Fin n→Fin L):ℝ)≤T.card ∧
      ∀ w∈T, MvPolynomial.eval (fun i => c (w i)) P=g w := by
  classical
  let axes := List.ofFn (fun i : Fin n => i)
  have length : axes.length=n := List.length_ofFn
  obtain ⟨labels,shape,distinct,T,mass,cert⟩ := common_true_original_anchor_cube axes V dp lp keep
    (fun k hk => original_anchor_threshold_room dp room k (length ▸ hk))
  have cover (i : Fin n) : i∈labels.map Prod.fst := by
    rw [shape]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have separate : (labels.map Prod.fst).Nodup := by
    rw [shape]
    exact List.nodup_ofFn_ofInjective Function.injective_id
  obtain ⟨P,degree,agrees⟩ := global_model_from_genuine_anchor_rows c g V T labels
    (fun _ => ⟨0,lp⟩) cover separate (fun a ha eq => distinct a ha (ci eq)) cert (by
      intro a _ u hu hs ht
      obtain ⟨v,m,aff⟩ := rows a.1 u hu
      have self : Function.update u a.1 (u a.1)=u := Function.update_eq_self _ _
      have start : g u=v+c (u a.1)*m := by
        simpa only [self] using aff (u a.1) (self.symm ▸ hu)
      rw [start,aff _ hs,aff _ ht]
      ring)
  exact ⟨P,T,fun _ hw => original_anchor_cube_mem labels (cert _ hw),degree,length ▸ mass,agrees⟩

end E138Regularity.PhysicalProbeSampling
