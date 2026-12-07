import PartialAdditiveFrequencyPredictor

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical

theorem frequency_zero_side {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : ℕ)
    (φ : (Fin m → G) → H) (s h : Fin m → G) (i : Fin m) (degenerate : h i=0) :
    frequencyCubeValue m φ s h=0 := by
  have e := mixed_frequency_cocycle m φ s h i 0 0
  have hu : Function.update h i 0=h := by rw [← degenerate]; simp
  have hs : Function.update s i (s i+0)=s := by simp
  simp only [zero_add,hs,hu] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

/-- At the registered failure threshold, the selected fixed-origin
predictor is separately additive on a dense domain. It vanishes on every
coordinate hyperplane and predicts actual mixed differences of the same
heavy Fourier map on a positive fraction of all origin/side pairs. -/
theorem registered_partial_additive_predictor {k n M P : ℕ} (hk : 6≤k) (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let G := ZMod (P+1)
    let f (x : G) := balanced χ M x.val
    let γ := frequencyReciprocal (2^(15*k+22))
    ∃ (ξ : (Fin (n+1) → G) → AddChar G ℂ) (B : Finset (Fin (n+1) → G)) (s : Fin (n+1) → G),
      let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
      let D := CompleteFrequencyCube (fun w => w∈B) s
      let ψ := frequencyCubeValue (n+1) F s
      (∀ w∈B, (derivativeDelta k)^8/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w))) ∧
      (∀ h h', D h → (∀ i, h' i=0 ∨ h' i=h i) → D h') ∧
      (∀ (h : Fin (n+1) → G) (i : Fin (n+1)), h i=0 → ψ h=0) ∧
      (∀ h i (a b : G), D (Function.update h i a) → D (Function.update h i b) → D (Function.update h i (a+b)) →
        ψ (Function.update h i (a+b))=ψ (Function.update h i a)+ψ (Function.update h i b)) ∧
      γ ≤ (𝔼 h : Fin (n+1) → G, if D h then (1:ℝ) else 0) ∧
      γ ≤ 𝔼 r : Fin (n+1) → G, 𝔼 h : Fin (n+1) → G,
        if CompleteFrequencyCube (fun w => w∈B) r h ∧ D h ∧ frequencyCubeValue (n+1) F r h=ψ h then 1 else 0 := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  obtain ⟨ξ,B,s,heavy,intrinsic,hit⟩ := registered_anchored_frequency_predictor hk hn χ prime failure
  let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
  let D := CompleteFrequencyCube (fun w => w∈B) s
  let ψ := frequencyCubeValue (n+1) F s
  let good (r h : Fin (n+1) → ZMod (P+1)) :=
    CompleteFrequencyCube (fun w => w∈B) r h ∧ D h ∧ frequencyCubeValue (n+1) F r h=ψ h
  have bar (r h : Fin (n+1) → ZMod (P+1)) :
      (if good r h then (1:ℝ) else 0) ≤ (if D h then (1:ℝ) else 0) := by
    by_cases g : good r h
    · simp [g,g.2.1]
    · simp only [if_neg g]
      split <;> norm_num
  have lower := hit.trans (Finset.expect_le_expect (s:=univ) (fun r _ =>
    Finset.expect_le_expect (s:=univ) (fun h _ => bar r h)))
  rw [Fintype.expect_const] at lower
  exact ⟨ξ,B,s,heavy,anchored_cube_domain_downward _ _ s,frequency_zero_side _ F s,anchored_frequency_partial_additivity _ _ F intrinsic s,lower,hit⟩

end E138Regularity.Higher
