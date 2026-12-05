import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Vega13Embedding

def H1 : Prop :=
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    (∀ z, 0 ≤ w z) →
    (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) < 2 / 5 →
    w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) < 2 / 5 →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : Fin 5 ⊕ Fin 8, ∑ y : Fin 5 ⊕ Fin 8,
        match x, y with
        | Sum.inl p, Sum.inl q =>
            if 2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3 then s x * s y else 0
        | Sum.inl p, Sum.inr t =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
        | Sum.inr t, Sum.inl p =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
        | Sum.inr t₁, Sum.inr t₂ =>
            if (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
               (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
               (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
               (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
               (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) then s x * s y else 0) ≤ 1

def H2 : Prop :=
  ∀ (i : ℕ), 3 ≤ i → ∀ w : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
    (∀ z, 0 ≤ w z) →
    (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) < 2 / 5 →
    w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) < 2 / 5 →
    ∃ s : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : Fin (3 * i - 1) ⊕ Fin 8, ∑ y : Fin (3 * i - 1) ⊕ Fin 8,
        match x, y with
        | Sum.inl p, Sum.inl q =>
            if i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
               (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1 then s x * s y else 0
        | Sum.inl p, Sum.inr t =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val) then s x * s y else 0
        | Sum.inr t, Sum.inl p =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val) then s x * s y else 0
        | Sum.inr t₁, Sum.inr t₂ =>
            if (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
               (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
               (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
               (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
               (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) then s x * s y else 0) ≤ 1

abbrev V (i : ℕ) := Fin (3*i-1) ⊕ Fin 8
def inner : Fin 5 → Fin 8 := ![0, 1, 3, 4, 6]
def emb : V 2 → V 3 := Sum.map inner id

def pad (f : V 2 → ℝ) : V 3 → ℝ :=
  Sum.elim ![f (.inl 0), f (.inl 1), 0, f (.inl 2), f (.inl 3), 0, f (.inl 4), 0]
    (fun z => f (.inr z))

lemma pad_at (f : V 2 → ℝ) (x : V 2) : pad f (emb x) = f x := by
  rcases x with p | t
  · fin_cases p <;> rfl
  · rfl

lemma sum_on_image (f : V 3 → ℝ)
    (h₂ : f (.inl 2) = 0) (h₅ : f (.inl 5) = 0) (h₇ : f (.inl 7) = 0) :
    (∑ z : V 2, f (emb z)) = ∑ z : V 3, f z := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  change (∑ p : Fin 5, f (.inl (inner p))) = ∑ q : Fin 8, f (.inl q)
  simp [Fin.sum_univ_succ, inner, h₂, h₅, h₇]

def edge (i : ℕ) (x y : V i) : Bool :=
  match x, y with
  | .inl p, .inl q => decide (i ≤ (q.val + (3*i-1) - p.val) % (3*i-1) ∧
      (q.val + (3*i-1) - p.val) % (3*i-1) ≤ 2*i-1)
  | .inl p, .inr t | .inr t, .inl p =>
      decide (((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2*i) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 2*i ≤ p.val))
  | .inr a, .inr b =>
      decide ((a.val < 6 ∧ b.val < 6 ∧ ((a.val+1)%6=b.val ∨ (b.val+1)%6=a.val)) ∨
        (a.val=6 ∧ (b.val=0 ∨ b.val=4 ∨ b.val=2 ∨ b.val=7)) ∨
        (b.val=6 ∧ (a.val=0 ∨ a.val=4 ∨ a.val=2 ∨ a.val=7)) ∨
        (a.val=7 ∧ (b.val=3 ∨ b.val=1 ∨ b.val=5 ∨ b.val=6)) ∨
        (b.val=7 ∧ (a.val=3 ∨ a.val=1 ∨ a.val=5 ∨ a.val=6)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem induced : ∀ x y : V 2, edge 3 (emb x) (emb y) = edge 2 x y := by decide

theorem energy_on_image (s : V 3 → ℝ)
    (h₂ : s (.inl 2) = 0) (h₅ : s (.inl 5) = 0) (h₇ : s (.inl 7) = 0) :
    (∑ x : V 2, ∑ y : V 2, if edge 2 x y then s (emb x)*s (emb y) else 0) =
    ∑ x : V 3, ∑ y : V 3, if edge 3 x y then s x*s y else 0 := by
  simp_rw [← induced]
  have innerSum (x : V 3) :=
    sum_on_image (fun y => if edge 3 x y then s x * s y else 0)
      (by simp [h₂]) (by simp [h₅]) (by simp [h₇])
  simp_rw [innerSum]
  exact sum_on_image (fun x => ∑ y : V 3, if edge 3 x y then s x * s y else 0)
    (by simp [h₂]) (by simp [h₅]) (by simp [h₇])
noncomputable def originalTerm (i : ℕ) (s : V i → ℝ) (x y : V i) : ℝ :=
  match x, y with
        | Sum.inl p, Sum.inl q =>
            if i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
               (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1 then s x * s y else 0
        | Sum.inl p, Sum.inr t =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val) then s x * s y else 0
        | Sum.inr t, Sum.inl p =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val) then s x * s y else 0
        | Sum.inr t₁, Sum.inr t₂ =>
            if (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
               (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
               (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
               (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
               (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) then s x * s y else 0


lemma term_as_edge (i : ℕ) (s : V i → ℝ) (x y : V i) :
    originalTerm i s x y = (if edge i x y then s x*s y else 0) := by
  rcases x with p | t <;> rcases y with q | u <;> simp only [originalTerm, edge, decide_eq_true_eq]

/-- The higher-index weighted hypothesis implies the registered thirteen-vertex statement. -/
theorem base_of_higher (higher : H2) : H1 := by
  intro w hw mass ab uv vx by_pos e0 e1
  have hp : ∀ z, 0 ≤ pad w z := by
    rintro (a | t)
    · fin_cases a <;> first | exact hw _ | exact le_rfl
    · exact hw _
  have hmass : ∑ z : V 3, pad w z = 1 := by
    rw [← sum_on_image (pad w) rfl rfl rfl]
    simpa only [pad_at] using mass
  obtain ⟨s, hcap, hs, henergy⟩ := higher 3 (by decide) (pad w) hp hmass ab uv vx by_pos e0 e1
  have off (j : Fin 8) (hj : pad w (.inl j) = 0) : s (.inl j) = 0 :=
    le_antisymm ((hcap (.inl j)).2.trans_eq hj) (hcap (.inl j)).1
  have h₂ := off 2 rfl
  have h₅ := off 5 rfl
  have h₇ := off 7 rfl
  refine ⟨fun z => s (emb z), ?_, (sum_on_image s h₂ h₅ h₇).trans hs, ?_⟩
  · intro z
    simpa only [pad_at] using hcap (emb z)
  · change 25 * (∑ x : V 2, ∑ y : V 2, originalTerm 2 (fun z => s (emb z)) x y) ≤ 1
    change 25 * (∑ x : V 3, ∑ y : V 3, originalTerm 3 s x y) ≤ 1 at henergy
    simp_rw [term_as_edge] at henergy ⊢
    rwa [energy_on_image s h₂ h₅ h₇]

end Vega13Embedding
#print axioms Vega13Embedding.base_of_higher
