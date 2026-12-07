import ConcentricSpectrumGaps

namespace Erdos132.PrincipalGapMultiplicity

open Finset Real
open scoped Classical

/-- Three different principal-angle starting positions cannot support one
fixed pair of positive consecutive gaps for a nonidentity cosine law. -/
theorem at_most_two {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (h k a b : ℝ)
    (positive : 0<b) (different : a≠0 ∨ b≠1)
    (hpos : 0<h) (hshort : h<π) (kpos : 0<k) (kshort : k<π)
    (left : ∀ i∈S, Real.cos (y i)=a+b*Real.cos (x i))
    (right : ∀ i∈S, Real.cos (y i+k)=a+b*Real.cos (x i+h))
    (range : ∀ i∈S, 0≤x i ∧ x i+h≤π) (inj : Set.InjOn x (S : Set ι)) :
    S.card≤2 := by
  classical
  by_contra! bad
  let pick (i : Fin 3) : S := (Fintype.equivFin S).symm
    ⟨i.val,by rw [Fintype.card_coe]; omega⟩
  have pinj : Function.Injective pick := by
    intro i j eq
    apply Fin.ext
    have vals := congrArg (fun v : S => ((Fintype.equivFin S) v).val) eq
    simpa only [pick,Equiv.apply_symm_apply] using vals
  let X (i : Fin 3) := x (pick i)+h/2
  let Y (i : Fin 3) := y (pick i)+k/2
  have angle (i : Fin 3) : X i∈Set.Icc 0 π := by
    obtain ⟨low,high⟩ := range _ (pick i).property
    dsimp [X]
    constructor <;> linarith
  have xinj : Function.Injective (fun i => Real.cos (X i)) := by
    intro i j same
    have eq : X i=X j := Real.strictAntiOn_cos.injOn (angle i) (angle j) same
    apply pinj
    apply Subtype.ext
    apply inj (pick i).property (pick j).property
    dsimp [X] at eq
    linarith only [eq]
  apply Erdos132.ConcentricSpectrumGaps.no_three X Y (h/2) (k/2) a b positive different
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  · apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  · apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  · exact xinj
  · intro i
    simpa only [X,Y,add_sub_cancel_right] using left _ (pick i).property
  · intro i
    have hx : X i+h/2=x (pick i)+h := by dsimp [X]; ring
    have hy : Y i+k/2=y (pick i)+k := by dsimp [Y]; ring
    rw [hx,hy]
    exact right _ (pick i).property

/-- Translate the planar edge endpoints. Its two endpoints determine the
two increments. Once the original index is known they also determine the
translation, so translation does not increase the two-preimage bound. -/
theorem translated_fiber {ι : Type*} (I : Finset ι) (T : Finset (ℝ×ℝ))
    (first last : ι → ℝ×ℝ)
    (gapBound : ∀ h k : ℝ, (I.filter (fun i =>
      (last i).1-(first i).1=h ∧ (last i).2-(first i).2=k)).card≤2)
    (start finish : ℝ×ℝ) :
    ((T ×ˢ I).filter (fun e => first e.2+e.1=start ∧ last e.2+e.1=finish)).card≤2 := by
  classical
  let S := (T ×ˢ I).filter (fun e => first e.2+e.1=start ∧ last e.2+e.1=finish)
  let K := I.filter (fun i => (last i).1-(first i).1=finish.1-start.1 ∧
    (last i).2-(first i).2=finish.2-start.2)
  have bounds : ∀ e∈S, e.2∈K := by
    rintro ⟨t,i⟩ mem
    obtain ⟨m,h₁,h₂⟩ := mem_filter.mp mem
    refine mem_filter.mpr ⟨(mem_product.mp m).2,?_⟩
    rw [←h₁,←h₂]
    change (last i).1-(first i).1=(last i).1+t.1-((first i).1+t.1) ∧
      (last i).2-(first i).2=(last i).2+t.2-((first i).2+t.2)
    constructor <;> ring
  have inj : Set.InjOn Prod.snd (S : Set ((ℝ×ℝ)×ι)) := by
    rintro ⟨s,i⟩ si ⟨t,j⟩ tj eq
    change i=j at eq
    subst j
    have e₁ : first i+s=start := (mem_filter.mp si).2.1
    have e₂ : first i+t=start := (mem_filter.mp tj).2.1
    have st : s=t := add_left_cancel (e₁.trans e₂.symm)
    subst t
    rfl
  exact (card_le_card_of_injOn Prod.snd bounds inj).trans (gapBound _ _)

end Erdos132.PrincipalGapMultiplicity
#print axioms Erdos132.PrincipalGapMultiplicity.at_most_two
#print axioms Erdos132.PrincipalGapMultiplicity.translated_fiber
