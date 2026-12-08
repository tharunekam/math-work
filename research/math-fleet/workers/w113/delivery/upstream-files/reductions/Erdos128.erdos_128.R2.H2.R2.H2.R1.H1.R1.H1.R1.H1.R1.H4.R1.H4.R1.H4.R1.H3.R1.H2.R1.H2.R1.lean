import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-! Half-mass cuts on actual Vega13 vertex subsets. Each chosen half-space follows the verified endpoint certificate tree. -/
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
open scoped Classical

def H1 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    let cut := fun (m : ℕ) => ∑ z : Fin 5 ⊕ Fin 8, if m.testBit (match z with | .inl i => i.val | .inr j => 5 + j.val) then w z else -w z
    (∀ m ∈ ([3667, 5767, 1619, 1671, 5420] : List ℕ), 0 ≤ cut m) →
    (∀ m ∈ ([2364, 5771, 4920, 7512, 3409, 3207, 5255] : List ℕ), cut m < 0) →
    w (Sum.inl 0) + w (Sum.inl 4) < 11 / 50 →
    w (Sum.inl 1) + w (Sum.inl 2) < 11 / 50 →
    w (Sum.inl 0) + w (Sum.inl 1) < 11 / 50 →
    w (Sum.inl 2) + w (Sum.inl 3) < 11 / 50 →
    w (Sum.inl 3) + w (Sum.inl 4) < 11 / 50 →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H2 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    let cut := fun (m : ℕ) => ∑ z : Fin 5 ⊕ Fin 8, if m.testBit (match z with | .inl i => i.val | .inr j => 5 + j.val) then w z else -w z
    (∀ m ∈ ([3667, 5767, 1619, 1671] : List ℕ), 0 ≤ cut m) →
    (∀ m ∈ ([2364, 5771, 4920, 7512, 3409, 3207, 5255, 5420] : List ℕ), cut m < 0) →
    w (Sum.inl 0) + w (Sum.inl 4) < 11 / 50 →
    w (Sum.inl 1) + w (Sum.inl 2) < 11 / 50 →
    w (Sum.inl 0) + w (Sum.inl 1) < 11 / 50 →
    w (Sum.inl 2) + w (Sum.inl 3) < 11 / 50 →
    w (Sum.inl 3) + w (Sum.inl 4) < 11 / 50 →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H3 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    let cut := fun (m : ℕ) => ∑ z : Fin 5 ⊕ Fin 8, if m.testBit (match z with | .inl i => i.val | .inr j => 5 + j.val) then w z else -w z
    (∀ m ∈ ([3667, 5767, 1619, 3398] : List ℕ), 0 ≤ cut m) →
    (∀ m ∈ ([2364, 5771, 4920, 7512, 3409, 3207, 5255, 1671] : List ℕ), cut m < 0) →
    w (Sum.inl 0) + w (Sum.inl 4) < 11 / 50 →
    w (Sum.inl 1) + w (Sum.inl 2) < 11 / 50 →
    w (Sum.inl 0) + w (Sum.inl 1) < 11 / 50 →
    w (Sum.inl 2) + w (Sum.inl 3) < 11 / 50 →
    w (Sum.inl 3) + w (Sum.inl 4) < 11 / 50 →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H4 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    let cut := fun (m : ℕ) => ∑ z : Fin 5 ⊕ Fin 8, if m.testBit (match z with | .inl i => i.val | .inr j => 5 + j.val) then w z else -w z
    (∀ m ∈ ([3667, 5767, 1619] : List ℕ), 0 ≤ cut m) →
    (∀ m ∈ ([2364, 5771, 4920, 7512, 3409, 3207, 5255, 1671, 3398] : List ℕ), cut m < 0) →
    w (Sum.inl 0) + w (Sum.inl 4) < 11 / 50 →
    w (Sum.inl 1) + w (Sum.inl 2) < 11 / 50 →
    w (Sum.inl 0) + w (Sum.inl 1) < 11 / 50 →
    w (Sum.inl 2) + w (Sum.inl 3) < 11 / 50 →
    w (Sum.inl 3) + w (Sum.inl 4) < 11 / 50 →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro g1 g2 g3 g4 w cut oldP oldN h1 h2 l0 l3 l4 hn hmass hp h10 h30 h43 hP hD hI
  by_cases a : 0 ≤ cut 1671
  · by_cases b : 0 ≤ cut 5420
    · apply g1 w
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact oldP 3667 (by decide)
        · exact oldP 5767 (by decide)
        · exact oldP 1619 (by decide)
        · exact a
        · exact b
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact oldN 2364 (by decide)
        · exact oldN 5771 (by decide)
        · exact oldN 4920 (by decide)
        · exact oldN 7512 (by decide)
        · exact oldN 3409 (by decide)
        · exact oldN 3207 (by decide)
        · exact oldN 5255 (by decide)
      · exact h1
      · exact h2
      · exact l0
      · exact l3
      · exact l4
      · exact hn
      · exact hmass
      · exact hp
      · exact h10
      · exact h30
      · exact h43
      · exact hP
      · exact hD
      · exact hI
    · apply g2 w
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact oldP 3667 (by decide)
        · exact oldP 5767 (by decide)
        · exact oldP 1619 (by decide)
        · exact a
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact oldN 2364 (by decide)
        · exact oldN 5771 (by decide)
        · exact oldN 4920 (by decide)
        · exact oldN 7512 (by decide)
        · exact oldN 3409 (by decide)
        · exact oldN 3207 (by decide)
        · exact oldN 5255 (by decide)
        · exact (lt_of_not_ge b)
      · exact h1
      · exact h2
      · exact l0
      · exact l3
      · exact l4
      · exact hn
      · exact hmass
      · exact hp
      · exact h10
      · exact h30
      · exact h43
      · exact hP
      · exact hD
      · exact hI
  · by_cases b : 0 ≤ cut 3398
    · apply g3 w
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact oldP 3667 (by decide)
        · exact oldP 5767 (by decide)
        · exact oldP 1619 (by decide)
        · exact b
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact oldN 2364 (by decide)
        · exact oldN 5771 (by decide)
        · exact oldN 4920 (by decide)
        · exact oldN 7512 (by decide)
        · exact oldN 3409 (by decide)
        · exact oldN 3207 (by decide)
        · exact oldN 5255 (by decide)
        · exact (lt_of_not_ge a)
      · exact h1
      · exact h2
      · exact l0
      · exact l3
      · exact l4
      · exact hn
      · exact hmass
      · exact hp
      · exact h10
      · exact h30
      · exact h43
      · exact hP
      · exact hD
      · exact hI
    · apply g4 w
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact oldP 3667 (by decide)
        · exact oldP 5767 (by decide)
        · exact oldP 1619 (by decide)
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact oldN 2364 (by decide)
        · exact oldN 5771 (by decide)
        · exact oldN 4920 (by decide)
        · exact oldN 7512 (by decide)
        · exact oldN 3409 (by decide)
        · exact oldN 3207 (by decide)
        · exact oldN 5255 (by decide)
        · exact (lt_of_not_ge a)
        · exact (lt_of_not_ge b)
      · exact h1
      · exact h2
      · exact l0
      · exact l3
      · exact l4
      · exact hn
      · exact hmass
      · exact hp
      · exact h10
      · exact h30
      · exact h43
      · exact hP
      · exact hD
      · exact hI

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
