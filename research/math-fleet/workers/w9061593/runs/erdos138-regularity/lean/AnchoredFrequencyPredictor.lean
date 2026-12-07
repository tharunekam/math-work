import IndependentFrequencyCubes
import RegisteredFrequencyCubePairs

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical

def frequencyConstantBits : (m : ℕ) → Bool → FrequencyCubeBits m
  | 0, _ => ()
  | m+1,b => (b,frequencyConstantBits m b)

def frequencyCubePoint {G : Type*} [AddCommGroup G] :
    (m : ℕ) → (Fin m → G) → (Fin m → G) → FrequencyCubeBits m → (Fin m → G)
  | 0,r,_,_ => r
  | m+1,r,h,z => Fin.cons (r 0+(if z.1 then h 0 else 0)) (frequencyCubePoint m (Fin.tail r) (Fin.tail h) z.2)

theorem first_frequency_cube {G : Type*} [AddCommGroup G] (m : ℕ)
    (r g h : Fin m → G) (z : FrequencyCubeBits m) :
    cyclicFrequencyGrid m r g h (frequencyConstantBits m false) z=frequencyCubePoint m r h z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases z with ⟨b,z⟩
    simp only [cyclicFrequencyGrid,frequencyConstantBits,frequencyCubePoint,frequencyAxisValue,
      Bool.false_eq_true,if_false,add_zero,ih]

theorem last_frequency_cube {G : Type*} [AddCommGroup G] (m : ℕ)
    (r g h : Fin m → G) (z : FrequencyCubeBits m) :
    cyclicFrequencyGrid m r g h (frequencyConstantBits m true) z=frequencyCubePoint m (r+g) h z := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rcases z with ⟨b,z⟩
    simp only [cyclicFrequencyGrid,frequencyConstantBits,frequencyCubePoint,frequencyAxisValue,
      if_true,Pi.add_apply,ih] <;> rfl

def frequencyCubeValue {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : ℕ)
    (φ : (Fin m → G) → H) (r h : Fin m → G) : H :=
  frequencyCubeAlternate m (fun z => φ (frequencyCubePoint m r h z))

/-- One fixed origin s predicts the mixed frequency increment at many
other origins and side choices. Its prediction is the actual cube value
of φ at s, and both entire cubes lie in the common domain. -/
theorem anchored_frequency_cube_predictor {p m : ℕ} [NeZero p] {H : Type*} [AddCommGroup H]
    (A : (Fin m → ZMod p) → Prop) (φ : (Fin m → ZMod p) → H) {γ : ℝ}
    (configurations : γ ≤ cyclicConfigurationAverage m (fun r g h =>
      if (∀ a b, A (cyclicFrequencyGrid m r g h a b)) ∧
        (∀ u v, frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h u z)) =
          frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h v z))) then 1 else 0)) :
    ∃ s : Fin m → ZMod p, γ ≤ 𝔼 r : Fin m → ZMod p, 𝔼 h : Fin m → ZMod p,
      if (∀ z, A (frequencyCubePoint m r h z)) ∧ (∀ z, A (frequencyCubePoint m s h z)) ∧
        frequencyCubeValue m φ r h=frequencyCubeValue m φ s h then (1:ℝ) else 0 := by
  classical
  let Full (r g h : Fin m → ZMod p) :=
    (∀ a b, A (cyclicFrequencyGrid m r g h a b)) ∧
      (∀ u v, frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h u z)) =
        frequencyCubeAlternate m (fun z => φ (cyclicFrequencyGrid m r g h v z)))
  let Same (s r h : Fin m → ZMod p) :=
    (∀ z, A (frequencyCubePoint m r h z)) ∧ (∀ z, A (frequencyCubePoint m s h z)) ∧
      frequencyCubeValue m φ r h=frequencyCubeValue m φ s h
  have imply (s r h : Fin m → ZMod p) (good : Full r (s-r) h) : Same s r h := by
    have ends : r+(s-r)=s := by abel
    have eq := good.2 (frequencyConstantBits m false) (frequencyConstantBits m true)
    refine ⟨?_,?_,?_⟩
    · intro z
      simpa only [first_frequency_cube] using good.1 (frequencyConstantBits m false) z
    · intro z
      simpa only [last_frequency_cube,ends] using good.1 (frequencyConstantBits m true) z
    · simpa only [first_frequency_cube,last_frequency_cube,ends,frequencyCubeValue] using eq
  have le (s r h : Fin m → ZMod p) : (if Full r (s-r) h then (1:ℝ) else 0) ≤
      (if Same s r h then (1:ℝ) else 0) := by
    by_cases full : Full r (s-r) h
    · simp [full,imply s r h full]
    · simp only [if_neg full]
      split <;> norm_num
  rw [independent_frequency_cube_origins] at configurations
  have lo := configurations.trans (Finset.expect_le_expect (fun s _ =>
    Finset.expect_le_expect (fun r _ => Finset.expect_le_expect (fun h _ => le s r h))))
  obtain ⟨s,_,hit⟩ := Finset.exists_le_of_le_expect (s:=univ) univ_nonempty lo
  exact ⟨s,hit⟩

theorem registered_anchored_frequency_predictor {k n M P : ℕ} (hk : 6≤k) (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ (ξ : (Fin (n+1) → ZMod (P+1)) → AddChar (ZMod (P+1)) ℂ)
        (B : Finset (Fin (n+1) → ZMod (P+1))) (s : Fin (n+1) → ZMod (P+1)),
      (∀ w∈B, (derivativeDelta k)^8/2 ≤ Complex.normSq (fourierCoeff
        (fun x => (multiDerivative f w x:ℂ)) (ξ w))) ∧
      IntrinsicFrequencyQuads (fun w => w∈B) (fun w => AddChar.zmodAddEquiv.symm (ξ w)) ∧
      frequencyReciprocal (2^(15*k+22)) ≤ 𝔼 r : Fin (n+1) → ZMod (P+1),
        𝔼 h : Fin (n+1) → ZMod (P+1),
          let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
          if (∀ z, frequencyCubePoint (n+1) r h z∈B) ∧ (∀ z, frequencyCubePoint (n+1) s h z∈B) ∧
            frequencyCubeValue (n+1) F r h=frequencyCubeValue (n+1) F s h then (1:ℝ) else 0 := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  obtain ⟨ξ,B,heavy,intrinsic,number⟩ := registered_agreeing_frequency_cubes hk hn χ prime failure
  obtain ⟨s,hit⟩ := anchored_frequency_cube_predictor (fun w => w∈B)
    (fun w => AddChar.zmodAddEquiv.symm (ξ w)) number
  exact ⟨ξ,B,s,heavy,intrinsic,hit⟩

end E138Regularity.Higher
