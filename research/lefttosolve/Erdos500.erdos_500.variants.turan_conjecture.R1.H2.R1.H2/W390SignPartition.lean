import W390WeakRegularity
import W390SignTests

namespace W390SignPartition

open W390SignTests W390WeakRegularity

variable {Ω X Y Z : Type*}

/-- One product of three sign tests, evaluated on the three coordinate maps. -/
def productTests (u : Ω → X) (v : Ω → Y) (w : Ω → Z) : Set (Ω → ℝ) :=
  {T | ∃ (A : X → ℝ) (B : Y → ℝ) (C : Z → ℝ),
    signValued A ∧ signValued B ∧ signValued C ∧
    ∀ a, T a = A (u a) * B (v a) * C (w a)}

private theorem sign_abs_one {U : Type*} {f : U → ℝ} (hf : signValued f) (x : U) :
    |f x| = 1 := by
  rcases hf x with h | h <;> simp [h]

theorem productTests_bounded (u : Ω → X) (v : Ω → Y) (w : Ω → Z) :
    ∀ T ∈ productTests u v w, ∀ a, |T a| ≤ 1 := by
  rintro T ⟨A, B, C, hA, hB, hC, hT⟩ a
  simp [hT a, abs_mul, sign_abs_one hA, sign_abs_one hB, sign_abs_one hC]

/-- Record one more sign at the front of a binary color vector. -/
noncomputable def prepend {U : Type*} {k : ℕ} (f : U → ℝ) (color : U → Fin k → Bool)
    (x : U) : Fin (k + 1) → Bool := by
  classical
  exact Fin.cases (decide (f x = 1)) (color x)

private theorem same_tail {U : Type*} {k : ℕ} {f : U → ℝ} {color : U → Fin k → Bool}
    {x y : U} (h : prepend f color x = prepend f color y) : color x = color y := by
  funext i
  simpa only [prepend, Fin.cases_succ] using congrFun h i.succ

private theorem same_sign {U : Type*} {k : ℕ} {f : U → ℝ} (hf : signValued f)
    {color : U → Fin k → Bool} {x y : U} (h : prepend f color x = prepend f color y) :
    f x = f y := by
  have bit := congrFun h 0
  rcases hf x with hx | hx <;> rcases hf y with hy | hy
  · exact hx.trans hy.symm
  · norm_num [prepend, hx, hy] at bit
  · norm_num [prepend, hx, hy] at bit
  · exact hx.trans hy.symm

/-- Each clipped update adds one bit to the color of each coordinate. -/
theorem colors_of_chain (u : Ω → X) (v : Ω → Y) (w : Ω → Z)
    {ε : ℝ} {I : (Ω → ℝ) → Prop} {k : ℕ} {F G : Ω → ℝ}
    (h : W390Iteration.Chain (Update (productTests u v w) ε) I k F G) :
    ∃ (cx : X → Fin k → Bool) (cy : Y → Fin k → Bool) (cz : Z → Fin k → Bool),
      ∀ p q, F p = F q → cx (u p) = cx (u q) → cy (v p) = cy (v q) →
        cz (w p) = cz (w q) → G p = G q := by
  induction h with
  | nil _ =>
    exact ⟨fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ h _ _ _ => h⟩
  | cons _ hstep _ ih =>
    obtain ⟨T, hT, s, _, hnext⟩ := hstep
    obtain ⟨A, B, C, hA, hB, hC, hTval⟩ := hT
    obtain ⟨cx, cy, cz, hcols⟩ := ih
    refine ⟨prepend A cx, prepend B cy, prepend C cz, ?_⟩
    intro p q hstart hx hy hz
    apply hcols p q _ (same_tail hx) (same_tail hy) (same_tail hz)
    have ht : T p = T q := by
      rw [hTval p, hTval q, same_sign hA hx, same_sign hB hy, same_sign hC hz]
    simp only [hnext, hstart, ht]

theorem card_colors_le {U : Type*} [Fintype U] {k : ℕ} (color : U → Fin k → Bool) :
    (Finset.univ.image color).card ≤ 2 ^ k := by
  simpa using Finset.card_le_univ (Finset.univ.image color)

/-- A predictor constant on joint color classes factors through a bounded table,
including color triples that do not occur in the sample space. -/
theorem exists_color_table {A B C : Type*} (a : Ω → A) (b : Ω → B) (c : Ω → C)
    (G : Ω → ℝ) (hG : ∀ p, |G p| ≤ 1)
    (hconst : ∀ p q, a p = a q → b p = b q → c p = c q → G p = G q) :
    ∃ table : A → B → C → ℝ, (∀ x y z, |table x y z| ≤ 1) ∧
      ∀ p, table (a p) (b p) (c p) = G p := by
  classical
  let table := fun x y z =>
    if h : ∃ p : Ω, a p = x ∧ b p = y ∧ c p = z then G h.choose else 0
  refine ⟨table, ?_, ?_⟩
  · intro x y z
    by_cases h : ∃ p : Ω, a p = x ∧ b p = y ∧ c p = z
    · simpa only [table, dif_pos h] using hG h.choose
    · simp [table, h]
  · intro p
    have h : ∃ q : Ω, a q = a p ∧ b q = b p ∧ c q = c p := ⟨p, rfl, rfl, rfl⟩
    simpa only [table, dif_pos h] using
      hconst h.choose p h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

/-- A bounded signal admits a three-coordinate predictor on at most `2^k` colors
per coordinate, with residual trilinear discrepancy at most `ε * |Ω|`. -/
theorem exists_pair_partition [Fintype Ω] [Nonempty Ω] [Fintype X] [Fintype Y] [Fintype Z]
    (u : Ω → X) (v : Ω → Y) (w : Ω → Z) (F : Ω → ℝ) (hF : ∀ a, |F a| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (G : Ω → ℝ) (cx : X → Fin k → Bool) (cy : Y → Fin k → Bool)
      (cz : Z → Fin k → Bool), k ≤ ⌊(1 : ℝ) / ε ^ 2⌋₊ ∧ (∀ a, |G a| ≤ 1) ∧
      (∀ p q, cx (u p) = cx (u q) → cy (v p) = cy (v q) → cz (w p) = cz (w q) →
        G p = G q) ∧
      ∀ A B C, (∀ x, |A x| ≤ 1) → (∀ y, |B y| ≤ 1) → (∀ z, |C z| ≤ 1) →
        |trilinear u v w (fun a => F a - G a) A B C| ≤ ε * (Fintype.card Ω : ℝ) := by
  obtain ⟨k, G, hk, hc, hG, htest⟩ :=
    weak_regularity F hF (productTests u v w) (productTests_bounded u v w) hε
  obtain ⟨cx, cy, cz, hcols⟩ := colors_of_chain u v w hc
  refine ⟨k, G, cx, cy, cz, hk, hG, fun p q => hcols p q rfl, ?_⟩
  apply bound_of_sign_tests
  intro A B C hA hB hC
  exact htest (fun a => A (u a) * B (v a) * C (w a))
    ⟨A, B, C, hA, hB, hC, fun _ => rfl⟩

end W390SignPartition
