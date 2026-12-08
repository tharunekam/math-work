import OriginalFrequentCyclicEnergy

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

/-- Physical coordinate of the single original vertex selected by the frozen
endpoint argument. Its translation is common to every block in that grid. -/
noncomputable def originalPhysicalWindowStart {p n : ℕ} (t : ZMod p) (b : Fin n → ZMod p)
    (v : Fin (n+1) → Bool) : ZMod p :=
  let U := physicalMask (finSuccEquiv' (0:Fin (n+1))) v
  t+∑ i ∈ U, Option.elim i 0 b

noncomputable def originalPhysicalWindowPhase {p n : ℕ}
    (P : Finset (Option (Fin n)) → (ZMod p)[X]) (χ : AddChar (ZMod p) ℂ)
    (v : Fin (n+1) → Bool) (x : ZMod p) : ℂ :=
  let U := physicalMask (finSuccEquiv' (0:Fin (n+1))) v
  orientVertex v (χ ((P U).eval x))

private theorem orient_vertex_real_scalar {m : ℕ} (v : Fin m → Bool) (r : ℝ) (z : ℂ) :
    orientVertex v ((r:ℂ)*z)=(r:ℂ)*orientVertex v z := by
  have all (j : ℕ) : ((fun t : ℂ => conj t)^[j]) ((r:ℂ)*z)=
      (r:ℂ)*((fun t : ℂ => conj t)^[j]) z := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',ih,map_mul,Complex.conj_ofReal]
  exact all _

private theorem original_component_real_scalar (π : ℂ → ℝ) (component : π=Complex.re ∨ π=Complex.im)
    (r : ℝ) (z : ℂ) : π ((r:ℂ)*z)=r*π z := by
  rcases component with rfl|rfl
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]

/-- Pull a single real component all the way back through its zero extension.
Both the old coordinate and its original character phase appear explicitly. -/
theorem exact_real_component_window {p p' n : ℕ} (K : ℕ)
    (P : Finset (Option (Fin n)) → (ZMod p)[X]) (f : ZMod p → ℝ) (χ : AddChar (ZMod p) ℂ)
    (q t : ZMod p) (b : Fin n → ZMod p) (v : Fin (n+1) → Bool)
    (π : ℂ → ℝ) (component : π=Complex.re ∨ π=Complex.im) (z : ZMod p') :
    π (windowExtension K (originalWindowSignal P f χ q t b v) z)=
      if z.val<K then
        let x := originalPhysicalWindowStart t b v+q*(z.val:ZMod p)
        f x*π (originalPhysicalWindowPhase P χ v x)
      else 0 := by
  by_cases h : z.val<K
  · simp only [windowExtension,if_pos h,originalWindowSignal,originalPhysicalWindowStart,originalPhysicalWindowPhase]
    exact (congrArg π (orient_vertex_real_scalar _ _ _)).trans (original_component_real_scalar π component _ _)
  · rcases component with rfl|rfl <;> simp [windowExtension,h]

/-- The actual leaf signal is supported precisely by the inherited window
cutoffs (subject to possible zeros of its original factors), and evaluates
there as the original real signal times its two original phase components. -/
theorem exact_two_stage_original_window {p₀ p₁ p₂ : ℕ} (K₁ K₂ : ℕ)
    (P₁ : Finset (Option (Fin 3)) → (ZMod p₀)[X]) (P₂ : Finset (Option (Fin 2)) → (ZMod p₁)[X])
    (f : ZMod p₀ → ℝ) (χ₁ : AddChar (ZMod p₀) ℂ) (χ₂ : AddChar (ZMod p₁) ℂ)
    (q₁ t₁ : ZMod p₀) (b₁ : Fin 3 → ZMod p₀) (v₁ : Fin 4 → Bool)
    (q₂ t₂ : ZMod p₁) (b₂ : Fin 2 → ZMod p₁) (v₂ : Fin 3 → Bool)
    (π₁ π₂ : ℂ → ℝ) (c₁ : π₁=Complex.re ∨ π₁=Complex.im) (c₂ : π₂=Complex.re ∨ π₂=Complex.im)
    (z : ZMod p₂) :
    let g₁ (y : ZMod p₁) := π₁ (windowExtension K₁ (originalWindowSignal P₁ f χ₁ q₁ t₁ b₁ v₁) y)
    π₂ (windowExtension K₂ (originalWindowSignal P₂ g₁ χ₂ q₂ t₂ b₂ v₂) z)=
      if z.val<K₂ then
        let y := originalPhysicalWindowStart t₂ b₂ v₂+q₂*(z.val:ZMod p₁)
        if y.val<K₁ then
          let x := originalPhysicalWindowStart t₁ b₁ v₁+q₁*(y.val:ZMod p₀)
          (f x*π₁ (originalPhysicalWindowPhase P₁ χ₁ v₁ x))*π₂ (originalPhysicalWindowPhase P₂ χ₂ v₂ y)
        else 0
      else 0 := by
  intro g₁
  rw [exact_real_component_window K₂ P₂ g₁ χ₂ q₂ t₂ b₂ v₂ π₂ c₂ z]
  split
  · dsimp only [g₁]
    rw [exact_real_component_window K₁ P₁ f χ₁ q₁ t₁ b₁ v₁ π₁ c₁]
    split
    · rfl
    · exact zero_mul _
  · rfl

end E138Regularity.Higher
