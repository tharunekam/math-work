import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.CofinalBlocks
universe u v w z

variable {X : Type u} {K : Type v}

def Reach [LT X] (accept : List X → Prop) (history : List X) : ℕ → Prop
  | 0 => accept history
  | n + 1 => ∀ bound : X, ∃ x, bound < x ∧ Reach accept (x :: history) n

/-- Bounded families of cutoffs imply the cofinal pigeonhole principle. -/
theorem cofinal_colour [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    (bounded : ∀ f : K → X, ∃ b, ∀ k, f k ≤ b) (paint : X → K) :
    ∃ k, ∀ b : X, ∃ x, b < x ∧ paint x = k := by
  classical
  by_contra bad
  push Not at bad
  choose cut avoids using bad
  obtain ⟨b, hb⟩ := bounded cut
  obtain ⟨x, hx⟩ := exists_gt b
  exact avoids (paint x) x (lt_of_le_of_lt (hb _) hx) rfl

/-- A single colour admits arbitrary successive lower bounds in a finite block.
Histories list the most recent choice first. -/
theorem winning_colour [LT X]
    (pigeon : ∀ f : X → K, ∃ k, ∀ b : X, ∃ x, b < x ∧ f x = k)
    (paint : List X → K) (history : List X) (n : ℕ) :
    ∃ k, Reach (fun q => paint q = k) history n := by
  classical
  induction n generalizing history with
  | zero => exact ⟨paint history, rfl⟩
  | succ n ih =>
    choose c hc using fun x : X => ih (x :: history)
    obtain ⟨k, hk⟩ := pigeon c
    refine ⟨k, ?_⟩
    intro b
    obtain ⟨x, bx, hx⟩ := hk b
    exact ⟨x, bx, hx ▸ hc x⟩

variable {I : Type w}

/-- Realise a cofinal local rule by increasing well-founded recursion. -/
theorem ordered_choices [LinearOrder X] [Nonempty X] [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop))
    (bounded : ∀ (i : I) (g : ∀ j : I, j < i → X), ∃ b, ∀ j h, g j h ≤ b)
    (rule : I → (I → X) → X → Prop)
    (previous : ∀ i f g x, (∀ j, j < i → f j = g j) → rule i f x → rule i g x)
    (unbounded : ∀ i f b, ∃ x, b < x ∧ rule i f x) :
    ∃ f : I → X, StrictMono f ∧ ∀ i, rule i f (f i) := by
  classical
  let past (i : I) (g : ∀ j : I, j < i → X) := fun j =>
    if h : j < i then g j h else Classical.choice (inferInstance : Nonempty X)
  let cap (i : I) (g : ∀ j : I, j < i → X) := (bounded i g).choose
  let move (i : I) (g : ∀ j : I, j < i → X) :=
    (unbounded i (past i g) (cap i g)).choose
  let f : I → X := wf.fix move
  have step (i : I) : f i = move i (fun j _ => f j) := wf.fix_eq move i
  refine ⟨f, ?_, ?_⟩
  · intro j i h
    have le := (bounded i (fun z _ => f z)).choose_spec j h
    have lt := (unbounded i (past i (fun z _ => f z)) (cap i (fun z _ => f z))).choose_spec.1
    exact (lt_of_le_of_lt le lt).trans_eq (step i).symm
  · intro i
    have hr := (unbounded i (past i (fun z _ => f z)) (cap i (fun z _ => f z))).choose_spec.2
    rw [step i]
    apply previous _ _ _ _ ?_ hr
    intro j hj
    simp [past, hj]

/-- The first j entries of a finite word in reverse order. -/
def history {n : ℕ} (row : Fin n → X) : (j : ℕ) → j ≤ n → List X
  | 0, _ => []
  | j + 1, h => row ⟨j, by omega⟩ :: history row j (by omega)

private theorem history_congr {n : ℕ} (f g : Fin n → X) (j : ℕ) (hj : j ≤ n)
    (agree : ∀ k : Fin n, k.val < j → f k = g k) :
    history f j hj = history g j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change f ⟨j, by omega⟩ :: _ = g ⟨j, by omega⟩ :: _
    rw [agree ⟨j, by omega⟩ (by simp)]
    exact congrArg _ (ih (by omega) (fun k hk => agree k (by omega)))

variable {B : Type v}

/-- Realise any interleaving of disjoint finite blocks, including limit stages.
Each block has its own length and acceptable terminal words. -/
theorem realise_blocks [LinearOrder X] [Nonempty X] [NoMaxOrder X] [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop))
    (bounded : ∀ (i : I) (g : ∀ j : I, j < i → X), ∃ b, ∀ j h, g j h ≤ b)
    (n : B → ℕ) (ix : (Σ b, Fin (n b)) ≃ I)
    (inRow : ∀ b, StrictMono (fun j : Fin (n b) => ix ⟨b, j⟩))
    (accept : B → List X → Prop) (start : ∀ b, Reach (accept b) [] (n b)) :
    ∃ f : I → X, StrictMono f ∧
      ∀ b, accept b (history (fun j => f (ix ⟨b,j⟩)) (n b) (le_refl _)) := by
  let prior (p : Σ b, Fin (n b)) (f : I → X) :=
    history (fun j => f (ix ⟨p.1,j⟩)) p.2.val p.2.isLt.le
  let rule (p : Σ b, Fin (n b)) (f : I → X) (x : X) :=
    Reach (accept p.1) (prior p f) (n p.1 - p.2.val) →
      Reach (accept p.1) (x :: prior p f) (n p.1 - (p.2.val + 1))
  obtain ⟨f, mono, steps⟩ := ordered_choices wf bounded
    (fun i => rule (ix.symm i)) (by
      intro i f g x same
      obtain ⟨⟨b,j⟩, rfl⟩ := ix.surjective i
      simp only [Equiv.symm_apply_apply]
      have eq : prior ⟨b,j⟩ f = prior ⟨b,j⟩ g :=
        history_congr _ _ _ _ (fun k h => same _ (inRow b h))
      simp only [rule, eq, imp_self]) (by
      intro i f bound
      let p := ix.symm i
      by_cases ok : Reach (accept p.1) (prior p f) (n p.1 - p.2.val)
      · have pos := p.2.isLt
        have e : n p.1 - p.2.val = (n p.1 - (p.2.val + 1)) + 1 := by omega
        rw [e] at ok
        obtain ⟨x, hx, tend⟩ := ok bound
        exact ⟨x, hx, fun _ => tend⟩
      · obtain ⟨x, bx⟩ := exists_gt bound
        exact ⟨x, bx, fun h => (ok h).elim⟩)
  refine ⟨f, mono, fun b => ?_⟩
  have prefix_ok (j : ℕ) (hj : j ≤ n b) :
      Reach (accept b) (history (fun k => f (ix ⟨b,k⟩)) j hj) (n b - j) := by
    induction j with
    | zero => simpa [history] using start b
    | succ j ih =>
      let k : Fin (n b) := ⟨j, by omega⟩
      have step := steps (ix ⟨b,k⟩)
      simp only [Equiv.symm_apply_apply] at step
      exact step (ih (by omega))
  simpa [Reach] using prefix_ok (n b) (le_refl _)

/-- One colour realises every well-ordered shuffle of equal-size disjoint blocks
whose strict initial segments have bounded image in X. -/
theorem homogeneous_layout [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    (boundedColours : ∀ f : K → X, ∃ b, ∀ k, f k ≤ b)
    (paint : List X → K) (n : ℕ) :
    ∃ k, ∀ (Rows : Type w) (Events : Type z) [LinearOrder Events],
      ∀ (_wf : WellFounded ((· < ·) : Events → Events → Prop))
        (_boundedEvents : ∀ (i : Events) (g : ∀ j : Events, j < i → X), ∃ b, ∀ j h, g j h ≤ b)
        (ix : (Σ _ : Rows, Fin n) ≃ Events),
      (∀ b, StrictMono (fun j : Fin n => ix ⟨b,j⟩)) →
      ∃ f : Events → X, StrictMono f ∧
        ∀ b : Rows, paint (history (fun j => f (ix ⟨b,j⟩)) n (le_refl _)) = k := by
  obtain ⟨k, hk⟩ := winning_colour (cofinal_colour boundedColours) paint [] n
  refine ⟨k, ?_⟩
  intro Rows Events _ wf boundedEvents ix inRow
  exact realise_blocks wf boundedEvents (fun _ : Rows => n) ix inRow
    (fun _ q => paint q = k) (fun _ => hk)

end W868.CofinalBlocks
#print axioms W868.CofinalBlocks.cofinal_colour
#print axioms W868.CofinalBlocks.winning_colour
#print axioms W868.CofinalBlocks.ordered_choices
#print axioms W868.CofinalBlocks.realise_blocks
#print axioms W868.CofinalBlocks.homogeneous_layout
