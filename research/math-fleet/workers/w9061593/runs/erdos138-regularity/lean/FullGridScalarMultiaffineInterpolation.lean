import OriginalThreeSiteMultiaffineReduction

open Finset Classical MvPolynomial
namespace E138Regularity.PhysicalProbeSampling

/-- Scalar affine rows on a complete grid interpolate to one polynomial on
all its points, using the same pair of genuine chart coordinates on every axis. -/
theorem all_sites_multiaffine_of_full_affine_rows {K : Type*} [Field K] {n L : ℕ} (hl : 2≤L)
    (c : Fin L → K) (ci : Function.Injective c) (g : (Fin n → Fin L) → K)
    (rows : ∀ (i : Fin n) (u : Fin n → Fin L), ∃ a b : K,
      ∀ z : Fin L, g (Function.update u i z)=a+c z*b) :
    ∃ P : MvPolynomial (Fin n) K, (∀ i, P.degreeOf i≤1) ∧
      ∀ w : Fin n → Fin L, MvPolynomial.eval (fun i => c (w i)) P=g w := by
  classical
  let lo : Fin L := ⟨0,by omega⟩
  let hi : Fin L := ⟨1,by omega⟩
  let indices := List.ofFn (fun i : Fin n => i)
  let labels := indices.map (fun i => (i,lo,hi))
  have shape : labels.map Prod.fst=indices := by simp [labels,List.map_map,Function.comp_def]
  have cover (i : Fin n) : i∈labels.map Prod.fst := by
    rw [shape]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have separate : (labels.map Prod.fst).Nodup := by
    rw [shape]
    exact List.nodup_ofFn_ofInjective Function.injective_id
  have different (a : Fin n × Fin L × Fin L) (ha : a∈labels) : c a.2.1≠c a.2.2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    intro eq
    have bad := congrArg Fin.val (ci eq)
    exact Nat.zero_ne_one bad
  have cube (as : List (Fin n × Fin L × Fin L)) (u : Fin n → Fin L) : OriginalAnchorCube univ as u := by
    induction as generalizing u with
    | nil => exact Finset.mem_univ _
    | cons a rest ih =>
      obtain ⟨i,s,t⟩ := a
      exact ⟨ih u,ih _,ih _⟩
  obtain ⟨P,degree,agrees⟩ := global_model_from_genuine_anchor_rows c g univ univ labels
    (fun _ => lo) cover separate different (fun u _ => cube labels u) (by
      intro a _ u _ _ _
      obtain ⟨b,m,aff⟩ := rows a.1 u
      have self : g u=b+c (u a.1)*m := by
        simpa only [Function.update_eq_self] using aff (u a.1)
      rw [self,aff _,aff _]
      ring)
  exact ⟨P,degree,fun w => agrees w (mem_univ w)⟩

end E138Regularity.PhysicalProbeSampling
