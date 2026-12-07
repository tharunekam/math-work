import DenseManyCommonSections
import RegisteredSharedAnchoredBohr

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

private theorem update_frequency_head {G : Type*} {n : ℕ} (a b : G) (u : Fin n → G) :
    Function.update (Fin.cons b u) 0 a=Fin.cons a u := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp

/-- On every dense anchored predictor we can choose any admissible
number of *distinct* parallel sections for one unconditionally nonempty
common Bohr model. Its actual domain has a falling-factorial density
lower bound, and all sections are taken from this same anchor. -/
theorem many_parallel_anchored_models {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (B : Finset (Fin (n+1) → ZMod p))
    (laws : ∀ i, FrequencyLines ξ (Equiv.swap 0 i) B) (anchor : Fin (n+1) → ZMod p)
    {β : ℝ} (pos : 0<β)
    (mass : β ≤ 𝔼 w : Fin (n+1) → ZMod p,
      if CompleteFrequencyCube (fun v => v∈B) anchor w then (1:ℝ) else 0)
    (s r : ℕ) (cap : s ≤ Fintype.card (Fin n → ZMod p))
    (cut : (s:ℝ) ≤ β/2*(Fintype.card (Fin n → ZMod p):ℝ)) (hr : r≤s) :
    ∃ T : Finset (Fin n → ZMod p), T.card=r ∧
      let h : T → Fin (n+1) → ZMod p := fun j => Fin.cons 0 j.val
      let C := anchoredCommonSection B anchor h 0
      C.Nonempty ∧ (0:ZMod p) ∈ C ∧
        (β/2*(p:ℝ))*(s.descFactorial r:ℝ) ≤ C.card*((Fintype.card (Fin n → ZMod p)).descFactorial r:ℝ) ∧
        HasAnchoredSectionModel ξ B anchor h 0 := by
  classical
  let D (w : Fin (n+1) → ZMod p) := CompleteFrequencyCube (fun v => v∈B) anchor w
  let A := univ.filter D
  let E : (ZMod p × (Fin n → ZMod p)) ≃ (Fin (n+1) → ZMod p) :=
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun w => (w 0,Fin.tail w)
      left_inv := by rintro ⟨a,t⟩; simp
      right_inv := by intro w; simp }
  let N := frequencyFiber E A
  have mass' : β*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ (A.card:ℝ) := by
    have m : β ≤ (A.card:ℝ)/(Fintype.card (Fin (n+1) → ZMod p):ℝ) := by
      simpa [A,D,Fintype.expect_eq_sum_div_card,Finset.sum_boole] using mass
    exact (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Fin (n+1) → ZMod p)))).mp m
  have sums : (∑ x : ZMod p, ((N x).card:ℝ))=(A.card:ℝ) := by
    exact_mod_cast sum_frequency_fiber_sizes E A
  have tensor : β*(Fintype.card (ZMod p):ℝ)*(Fintype.card (Fin n → ZMod p):ℝ) ≤ ∑ x : ZMod p, ((N x).card:ℝ) := by
    rw [sums,mul_assoc]
    rw [← Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul] at mass'
    exact mass'
  obtain ⟨T,U,num,nonempty,number,inc⟩ := dense_many_common_sections N pos tensor s r cap cut hr
  let h : T → Fin (n+1) → ZMod p := fun j => Fin.cons 0 j.val
  let C := anchoredCommonSection B anchor h 0
  have sub : U ⊆ C := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro j
    have edge := (inc a ha) j.property
    have dw : D (Fin.cons a j.val) := (mem_filter.mp ((mem_filter.mp edge).2)).2
    change CompleteFrequencyCube (fun v => v∈B) anchor (Function.update (Fin.cons 0 j.val) 0 a)
    rw [update_frequency_head]
    exact dw
  have present : C.Nonempty := nonempty.mono sub
  refine ⟨T,num,present,common_anchor_zero B anchor h 0 present,?_,shared_anchored_bohr_extension ξ B laws anchor h 0⟩
  rw [ZMod.card] at number
  exact number.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card sub) (Nat.cast_nonneg _))

end E138Regularity.Higher
