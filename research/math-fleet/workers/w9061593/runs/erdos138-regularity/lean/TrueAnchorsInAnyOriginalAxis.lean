import SharpTwoTrueOriginalAnchors

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- Two fixed, genuinely observed values can anchor any specified original
axis of a dense box, without changing its physical coordinate system.
The retained sites and both substitutions are sites of the input set. -/
theorem select_true_anchors_in_original_axis {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}
    (i : I) (S : Finset (I → Fin J)) {d : ℝ} (dp : 0<d) (jp : 0<J)
    (mass : d*(Fintype.card (I → Fin J):ℝ)≤S.card) (room : 2≤d^3*(J:ℝ)) :
    ∃ s t : Fin J, s≠t ∧ ∃ T : Finset (I → Fin J),
      (d^3/2)*(Fintype.card (I → Fin J):ℝ)≤T.card ∧
        ∀ w∈T, w∈S ∧ Function.update w i s∈S ∧ Function.update w i t∈S := by
  classical
  let X := {j : I // j≠i} → Fin J
  let e : (I → Fin J) ≃ X × Fin J := (Equiv.funSplitAt i (Fin J)).trans (Equiv.prodComm _ _)
  let R := S.map e.toEmbedding
  let _ : Nonempty (Fin J) := ⟨⟨0,jp⟩⟩
  have card : (Fintype.card (I → Fin J):ℝ)=(Fintype.card X:ℝ)*J := by
    have h : Fintype.card (I → Fin J)=Fintype.card X*J :=
      (Fintype.card_congr e).trans (by rw [Fintype.card_prod,Fintype.card_fin])
    exact_mod_cast h
  have combined : d*(Fintype.card X:ℝ)*J≤R.card := by
    simpa only [R,card_map,card,mul_assoc] using mass
  obtain ⟨s,t,distinct,T,large,hits⟩ := sharp_two_true_anchors R dp (by simpa only [Fintype.card_fin] using combined)
    (by simpa only [Fintype.card_fin] using room)
  have recover {v : X × Fin J} (hv : v∈R) : e.symm v∈S := by
    obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hv
    change e u=v at eq
    rw [←eq,Equiv.symm_apply_apply]
    exact hu
  have sub (w : I → Fin J) (a : Fin J) : e (Function.update w i a)=((e w).1,a) := by
    apply Prod.ext
    · funext j
      change Function.update w i a j.val=w j.val
      exact Function.update_of_ne j.property a w
    · change Function.update w i a i=a
      exact Function.update_self _ _ _
  have lift (v : X × Fin J) (a : Fin J) : e.symm (v.1,a)=Function.update (e.symm v) i a := by
    apply e.injective
    rw [Equiv.apply_symm_apply,sub,Equiv.apply_symm_apply]
  refine ⟨s,t,distinct,T.map e.symm.toEmbedding,?_,?_⟩
  · simpa only [Finset.card_map,card,Fintype.card_fin,mul_assoc] using large
  · intro w hw
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp hw
    change e.symm v=w at eq
    subst w
    obtain ⟨old,left,right⟩ := hits v hv
    exact ⟨recover old,(lift v s) ▸ recover left,(lift v t) ▸ recover right⟩

end E138Regularity.PhysicalProbeSampling
