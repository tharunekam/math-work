import FormalConjectures.Other.Rule30

/-! # Minimum western support width for a black run ending in white

The R2 western recurrence forces a checkerboard prefix and one flipped terminal bit.
This gives the exact least support width for the finite block.
-/

namespace W51.ForcedWest

abbrev Row := ℕ → Bool

/-- One step on R2's western sites during a black boundary tick. Site zero is position -1. -/
def tick (x : Row) : Row
  | 0 => !(x 1)
  | j + 1 => xor (x (j + 2)) (x (j + 1) || x j)

def trace : ℕ → Row → Bool
  | 0, x => x 0
  | t + 1, x => trace t (tick x)

def stripe (j : ℕ) : Bool := decide (j % 2 = 1)

private theorem tick_stripe : tick stripe = stripe := by
  funext j
  cases j with
  | zero => decide
  | succ j =>
    by_cases h : j % 2 = 0
    · have h₁ : (j + 1) % 2 = 1 := by omega
      have h₂ : (j + 2) % 2 = 0 := by omega
      simp [tick, stripe, h, h₁, h₂]
    · have h₀ : j % 2 = 1 := by omega
      have h₁ : (j + 1) % 2 = 0 := by omega
      have h₂ : (j + 2) % 2 = 1 := by omega
      simp [tick, stripe, h₀, h₁, h₂]

private theorem trace_stripe (t : ℕ) : trace t stripe = false := by
  induction t with
  | zero => decide
  | succ t ih => simpa only [trace, tick_stripe] using ih

private theorem xor_cancel (a b c : Bool) : xor a c = xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- The first yet unread initial bit controls the current observation bijectively. -/
theorem trace_pivot (n : ℕ) (x y : Row) (hag : ∀ j < n, x j = y j) :
    trace n x = trace n y ↔ x n = y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have smaller : ∀ j < n, tick x j = tick y j := by
      intro j hj
      cases j with
      | zero => simp only [tick, hag 1 (by omega)]
      | succ j => simp only [tick, hag (j + 2) (by omega), hag (j + 1) (by omega), hag j (by omega)]
    change trace n (tick x) = trace n (tick y) ↔ _
    rw [ih (tick x) (tick y) smaller]
    cases n with
    | zero =>
      change (!(x 1)) = (!(y 1)) ↔ x 1 = y 1
      cases x 1 <;> cases y 1 <;> decide
    | succ j =>
      simp only [tick, hag (j + 1) (by omega), hag j (by omega), xor_cancel]

private theorem white_prefix (q : ℕ) (x : Row) :
    (∀ t < q, trace t x = false) ↔ ∀ j < q, x j = stripe j := by
  constructor
  · intro ht j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      apply (trace_pivot j x stripe (fun k hk => ih k hk (by omega))).mp
      rw [ht j hj, trace_stripe]
  · intro hx t ht
    have a := (trace_pivot t x stripe (fun k hk => hx k (by omega))).mpr (hx t ht)
    simpa only [trace_stripe] using a

/-- Black-time checks for q+1 consecutive black cells followed immediately by white. -/
def passes (q : ℕ) (x : Row) : Prop := (∀ t < q, trace t x = false) ∧ trace q x = true

theorem passes_iff (q : ℕ) (x : Row) : passes q x ↔
    (∀ j < q, x j = stripe j) ∧ x q ≠ stripe q := by
  unfold passes
  rw [white_prefix]
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨hx, fun he => ?_⟩
    have bad := (trace_pivot q x stripe hx).mpr he
    rw [ht, trace_stripe] at bad
    contradiction
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    cases ht : trace q x with
    | true => rfl
    | false => exact False.elim (he ((trace_pivot q x stripe hx).mp (ht.trans (trace_stripe q).symm)))

/-- q is the number of nonterminal black ticks. The block has q+1 black ticks. -/
def minimumWidth (q : ℕ) : ℕ := if q % 2 = 0 then q + 1 else q - 1

/-- Exact minimum initial western support width for a complete black run and its terminal fall. -/
theorem sharp_width (q K : ℕ) :
    (∃ x : Row, (∀ j, K ≤ j → x j = false) ∧ passes q x) ↔ minimumWidth q ≤ K := by
  constructor
  · rintro ⟨x, hK, hp⟩
    obtain ⟨hag, hne⟩ := (passes_iff q x).mp hp
    by_cases he : q % 2 = 0
    · simp only [minimumWidth, if_pos he]
      by_contra! h
      exact hne ((hK q (by omega)).trans (by simp [stripe, he]))
    · simp only [minimumWidth, if_neg he]
      by_contra! h
      have he' : q % 2 = 1 := by omega
      have hm : (q - 2) % 2 = 1 := by omega
      have bad := hag (q - 2) (by omega)
      rw [hK (q - 2) (by omega)] at bad
      simp [stripe, hm] at bad
  · intro hK
    let x : Row := fun j => if j < q then stripe j else if j = q then !(stripe j) else false
    refine ⟨x, ?_, (passes_iff q x).mpr ?_⟩
    · intro j hj
      by_cases h : j < q
      · have hm : j % 2 = 0 := by
          by_cases he : q % 2 = 0
          · simp [minimumWidth, he] at hK
            omega
          · simp [minimumWidth, he] at hK
            omega
        simp [x, h, stripe, hm]
      · by_cases e : j = q
        · subst j
          have hm : q % 2 = 1 := by
            by_contra hn
            have he : q % 2 = 0 := by omega
            simp [minimumWidth, he] at hK
            omega
          simp [x, stripe, hm]
        · simp [x, h, e]
    · constructor
      · intro j hj
        simp [x, hj]
      · change (if q < q then stripe q else if q = q then !(stripe q) else false) ≠ stripe q
        rw [if_neg (Nat.lt_irrefl q), if_pos rfl]
        cases stripe q <;> decide

/-- Transfer the finite calculation to any R2 evolution satisfying its tick equations in the window. -/
theorem trace_of_rows (n : ℕ) (X : ℕ → Row)
    (hX : ∀ t < n, X (t + 1) = tick (X t)) : trace n (X 0) = X n 0 := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    change trace n (tick (X 0)) = X (n + 1) 0
    rw [← hX 0 (by omega)]
    exact ih (fun t => X (t + 1)) (fun t ht => hX (t + 1) (by omega))

/-- The two equations of upstream reduction R2 imply the black-window tick exactly. -/
theorem black_ticks_of_R2 (w : ℕ → Bool) (X : ℕ → Row) (q : ℕ)
    (hw : ∀ t < q, w t = true)
    (h₀ : ∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t))
    (h₁ : ∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) :
    ∀ t < q, X (t + 1) = tick (X t) := by
  intro t ht
  funext j
  cases j with
  | zero =>
    change X (t + 1) 0 = !(X t 1)
    rw [h₀ t, hw t ht]
    cases X t 1 <;> cases X t 0 <;> rfl
  | succ j => exact h₁ t j

end W51.ForcedWest
