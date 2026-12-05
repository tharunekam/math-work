import FormalConjectures.Other.Rule30
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Finite western seeds for prescribed Rule 30 clocks

Left permutivity identifies length-m initial words with length-m neighbour traces.
Free observations at white ticks parameterize the surviving seeds.
-/

namespace W51.ForcedWestCylinders

abbrev Row := ℕ → Bool
abbrev Word (m : ℕ) := Fin m → Bool

def step (wall : Bool) (x : Row) : Row
  | 0 => xor (x 1) (x 0 || wall)
  | j + 1 => xor (x (j + 2)) (x (j + 1) || x j)

def trace : ℕ → (ℕ → Bool) → Row → Bool
  | 0, _, x => x 0
  | n + 1, w, x => trace n (fun t => w (t + 1)) (step (w 0) x)

def extend {m : ℕ} (x : Word m) (j : ℕ) : Bool :=
  if hj : j < m then x ⟨j, hj⟩ else false

def traceWord (w : ℕ → Bool) (m : ℕ) (x : Word m) : Word m :=
  fun i => trace i.val w (extend x)

private theorem xor_cancel (a b c : Bool) : xor a c = xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- Conditional on the nearer cells, time n observes the initial cell n bijectively. -/
theorem trace_pivot (n : ℕ) (w : ℕ → Bool) (x y : Row) (hag : ∀ j < n, x j = y j) :
    trace n w x = trace n w y ↔ x n = y n := by
  induction n generalizing w x y with
  | zero => rfl
  | succ n ih =>
    have smaller : ∀ j < n, step (w 0) x j = step (w 0) y j := by
      intro j hj
      cases j with
      | zero => simp only [step, hag 1 (by omega), hag 0 (by omega)]
      | succ j =>
        simp only [step, hag (j + 2) (by omega), hag (j + 1) (by omega), hag j (by omega)]
    change trace n _ (step (w 0) x) = trace n _ (step (w 0) y) ↔ _
    rw [ih _ _ _ smaller]
    cases n with
    | zero => simp only [step, hag 0 (by omega), xor_cancel]
    | succ j => simp only [step, hag (j + 1) (by omega), hag j (by omega), xor_cancel]

theorem trace_injective (w : ℕ → Bool) (m : ℕ) : Function.Injective (traceWord w m) := by
  intro x y hxy
  have hseed : ∀ j (hj : j < m), x ⟨j, hj⟩ = y ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hs : ∀ k < j, extend x k = extend y k := by
        intro k hk
        have hkm : k < m := by omega
        simpa only [extend, dif_pos hkm] using ih k hk hkm
      have ht := congrFun hxy ⟨j, hj⟩
      have hr := (trace_pivot j w (extend x) (extend y) hs).mp ht
      simpa only [extend, dif_pos hj] using hr
  funext i
  exact hseed i.val i.isLt

/-- All temporal western words, including arbitrary white-time readings, have unique width-m seeds. -/
noncomputable def wordEquiv (w : ℕ → Bool) (m : ℕ) : Word m ≃ Word m :=
  Equiv.ofBijective (traceWord w m)
    ⟨trace_injective w m, Finite.surjective_of_injective (trace_injective w m)⟩

abbrev White (w : ℕ → Bool) (m : ℕ) := {i : Fin m // ¬ w i.val = true}

def fits (w : ℕ → Bool) {m : ℕ} (b : Word m) : Prop :=
  ∀ i, w i.val = true → b i = !(w (i.val + 1))

def survives (w : ℕ → Bool) {m : ℕ} (x : Word m) : Prop := fits w (traceWord w m x)

/-- Forget the fixed black-time outputs and retain exactly the white-time bits. -/
private noncomputable def freeEquiv (w : ℕ → Bool) (m : ℕ) :
    {b : Word m // fits w b} ≃ (White w m → Bool) where
  toFun b i := b.val i.val
  invFun f := ⟨fun i => if h : w i.val = true then !(w (i.val + 1)) else f ⟨i, h⟩, by
    intro i hi
    simp only [dif_pos hi]⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    by_cases hi : w i.val = true
    · simpa only [dif_pos hi] using (b.property i hi).symm
    · simp only [dif_neg hi]
  right_inv f := by
    funext i
    simp only [dif_neg i.property]

private noncomputable def seedEquiv (w : ℕ → Bool) (m : ℕ) :
    {x : Word m // survives w x} ≃ {b : Word m // fits w b} where
  toFun x := ⟨wordEquiv w m x.val, x.property⟩
  invFun b := ⟨(wordEquiv w m).symm b.val, by
    change fits w ((wordEquiv w m) ((wordEquiv w m).symm b.val))
    simpa only [Equiv.apply_symm_apply] using b.property⟩
  left_inv x := Subtype.ext ((wordEquiv w m).symm_apply_apply x.val)
  right_inv b := Subtype.ext ((wordEquiv w m).apply_symm_apply b.val)

/-- Each assignment of white-phase bits corresponds to exactly one surviving finite seed. -/
noncomputable def survivorEquiv (w : ℕ → Bool) (m : ℕ) :
    {x : Word m // survives w x} ≃ (White w m → Bool) :=
  (seedEquiv w m).trans (freeEquiv w m)

theorem survivorEquiv_apply (w : ℕ → Bool) (m : ℕ) (x : {s : Word m // survives w s})
    (i : White w m) : survivorEquiv w m x i = traceWord w m x.val i.val := rfl

/-- There are exactly two choices per white tick and one per black tick. -/
theorem cylinder_count (w : ℕ → Bool) (m : ℕ) :
    Nat.card {x : Word m // survives w x} = 2 ^ (m - Nat.card {i : Fin m // w i.val = true}) := by
  classical
  have whites : Nat.card (White w m) = m - Nat.card {i : Fin m // w i.val = true} := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (Fintype.card_subtype_compl (fun i : Fin m => w i.val = true))
  rw [Nat.card_congr (survivorEquiv w m), Nat.card_fun, whites]
  simp [Nat.card_eq_fintype_card]

theorem finite_survivor (w : ℕ → Bool) (m : ℕ) :
    ∃ x : Word m, (∀ j, m ≤ j → extend x j = false) ∧ survives w x := by
  let x := (survivorEquiv w m).symm (fun _ => false)
  refine ⟨x.val, ?_, x.property⟩
  intro j hj
  simp [extend, Nat.not_lt.mpr hj]

/-- The trace is the western-neighbour sequence of any history satisfying R2's recurrence. -/
theorem trace_of_rows (n : ℕ) (w : ℕ → Bool) (X : ℕ → Row)
    (hX : ∀ t < n, X (t + 1) = step (w t) (X t)) : trace n w (X 0) = X n 0 := by
  induction n generalizing w X with
  | zero => rfl
  | succ n ih =>
    change trace n (fun t => w (t + 1)) (step (w 0) (X 0)) = X (n + 1) 0
    rw [← hX 0 (by omega)]
    exact ih (fun t => w (t + 1)) (fun t => X (t + 1)) (fun t ht => hX (t + 1) (by omega))

end W51.ForcedWestCylinders
