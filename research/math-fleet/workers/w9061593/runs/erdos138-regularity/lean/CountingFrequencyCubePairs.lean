import FrequencyCubeAgreement
import DenseParallelogramConfigurations

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- Choose the four points x,x+d,y,y+d in each independent coordinate.
The corresponding geometric origin is x, slide is y-x, and cube side is d. -/
noncomputable def cyclicConfigurationAverage {p : ℕ} [NeZero p] :
    (m : ℕ) → ((Fin m → ZMod p) → (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ) → ℝ
  | 0, F => F Fin.elim0 Fin.elim0 Fin.elim0
  | m+1, F => 𝔼 d : ZMod p, 𝔼 x : ZMod p, 𝔼 y : ZMod p,
      cyclicConfigurationAverage m (fun r g h => F (Fin.cons x r) (Fin.cons (y-x) g) (Fin.cons d h))

private theorem indicator_pair (A B : Prop) :
    (if A then (1:ℝ) else 0)*(if B then (1:ℝ) else 0)=(if A ∧ B then (1:ℝ) else 0) := by
  classical
  by_cases a:A <;> by_cases b:B <;> simp [a,b]

/-- The recursively computed score of the indicator counts exactly the
configurations for which every one of the 4^m actual tensor points lies in A. -/
theorem frequency_configuration_indicator {p : ℕ} [NeZero p] (m : ℕ)
    (A : (Fin m → ZMod p) → Prop) :
    frequencyConfigurationScore m (fun w => if A w then 1 else 0) =
      cyclicConfigurationAverage m (fun r g h => if ∀ a b, A (cyclicFrequencyGrid m r g h a b)
        then 1 else 0) := by
  classical
  induction m with
  | zero =>
    simp [frequencyConfigurationScore,cyclicConfigurationAverage,cyclicFrequencyGrid]
  | succ m ih =>
    let H (d x y : ZMod p) (t : Fin m → ZMod p) :=
      (A (Fin.cons x t) ∧ A (Fin.cons (x+d) t)) ∧ (A (Fin.cons y t) ∧ A (Fin.cons (y+d) t))
    have complete (d x y : ZMod p) (r g h : Fin m → ZMod p) :
        (∀ a b, H d x y (cyclicFrequencyGrid m r g h a b)) ↔
        ∀ a b, A (cyclicFrequencyGrid (m+1) (Fin.cons x r) (Fin.cons (y-x) g) (Fin.cons d h) a b) := by
      have shift : x+(y-x)=y := by abel
      constructor
      · intro full a b
        rcases a with ⟨a,u⟩
        rcases b with ⟨b,v⟩
        have z := full u v
        change (A _ ∧ A _) ∧ (A _ ∧ A _) at z
        cases a <;> cases b <;>
          simp only [cyclicFrequencyGrid,frequencyAxisValue,Fin.tail_cons,Fin.cons_zero,
            if_true,Bool.false_eq_true,if_false,add_zero,shift] <;> tauto
      · intro full a b
        have aa := full (false,a) (false,b)
        have ab := full (false,a) (true,b)
        have ba := full (true,a) (false,b)
        have bb := full (true,a) (true,b)
        simp only [cyclicFrequencyGrid,frequencyAxisValue,Fin.tail_cons,Fin.cons_zero,
          if_true,Bool.false_eq_true,if_false,add_zero,shift] at aa ab ba bb
        exact ⟨⟨aa,ab⟩,ba,bb⟩
    have step (d x y : ZMod p) :
        frequencyConfigurationScore m (fun t => if H d x y t then 1 else 0) =
          cyclicConfigurationAverage m (fun r g h =>
            if ∀ a b, A (cyclicFrequencyGrid (m+1) (Fin.cons x r) (Fin.cons (y-x) g) (Fin.cons d h) a b)
            then 1 else 0) := by
      rw [ih]
      apply congrArg (cyclicConfigurationAverage m)
      funext r g h
      rw [complete]
    simp only [frequencyConfigurationScore,cyclicConfigurationAverage,indicator_pair]
    exact congrArg (fun F : ZMod p → ZMod p → ZMod p → ℝ =>
      𝔼 d : ZMod p, 𝔼 x : ZMod p, 𝔼 y : ZMod p, F d x y) (funext fun d => funext fun x => funext fun y => step d x y)

/-- A β-density domain with its simultaneous fiber laws produces at least
β^(4^m) of all ambient cube configurations for which every translated
cube has exactly the same alternating frequency sum. -/
theorem many_agreeing_frequency_cubes {p : ℕ} [NeZero p] {H : Type*} [AddCommGroup H]
    (m : ℕ) (A : (Fin m → ZMod p) → Prop) (φ : (Fin m → ZMod p) → H)
    (law : IntrinsicFrequencyQuads A φ) {β : ℝ} (β0 : 0 ≤ β)
    (mass : β ≤ 𝔼 w : Fin m → ZMod p, if A w then (1:ℝ) else 0) :
    β^(4^m) ≤ cyclicConfigurationAverage m (fun r g h =>
      if (∀ a b, A (cyclicFrequencyGrid m r g h a b)) ∧
         (∀ u v, frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h u z)) =
          frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h v z))) then 1 else 0) := by
  classical
  have bound := (pow_le_pow_left₀ β0 mass (4^m)).trans (dense_frequency_configurations m
    (fun w => if A w then 1 else 0) (fun w => by split <;> norm_num))
  rw [frequency_configuration_indicator] at bound
  have equal (r g h : Fin m → ZMod p) :
      ((∀ a b, A (cyclicFrequencyGrid m r g h a b)) ∧
       (∀ u v, frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h u z)) =
        frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h v z)))) ↔
       (∀ a b, A (cyclicFrequencyGrid m r g h a b)) := by
    refine ⟨And.left,fun good => ⟨good,?_⟩⟩
    exact frequency_cube_translation_equal m _ (frequency_grid_respected m A φ law r g h good)
  simp only [equal]
  exact bound

end E138Regularity.Higher
