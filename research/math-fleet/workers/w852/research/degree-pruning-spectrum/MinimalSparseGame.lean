prelude
import Init.Classical
import Init.Omega

namespace SparseGame

variable {V : Type u}

def wins (N : V → V → Prop) (small : (V → Prop) → Prop) : Nat → V → Prop
  | 0, _ => True
  | n+1, v => ∀ B, small B → ∃ w, N v w ∧ ¬ B w ∧ wins N small n w

def sparse (N : V → V → Prop) (small : (V → Prop) → Prop) (f : V → Nat) : Prop :=
  ∀ v, small (fun w => N v w ∧ f v ≤ f w)

theorem bounded {N : V → V → Prop} {small : (V → Prop) → Prop}
    {f : V → Nat} (s : sparse N small f) (n : Nat) (v : V)
    (p : wins N small n v) : n ≤ f v := by
  induction n generalizing v with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    apply Classical.byContradiction
    intro fail
    cases p (fun w => N v w ∧ f v ≤ f w) (s v) with
    | intro w h =>
      have outside := h.2.1
      exact outside ⟨h.1,Nat.le_trans (by omega : f v ≤ n) (ih w h.2.2)⟩

private theorem existsFirst {P : Nat → Prop} (some : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  cases some with
  | intro n hit =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      exact Classical.byCases
        (fun earlier : ∃ m, m < n ∧ P m => by
          cases earlier with | intro m hm => exact ih m hm.1 hm.2)
        (fun none => ⟨n,hit,fun m hlt hp => none ⟨m,hlt,hp⟩⟩)

theorem least_sparse_rank {N : V → V → Prop} {small : (V → Prop) → Prop}
    (down : ∀ {A B : V → Prop}, (∀ w, A w → B w) → small B → small A)
    (loss : ∀ v, ∃ n, ¬ wins N small n v) :
    ∃ f : V → Nat, sparse N small f ∧
      (∀ v, wins N small (f v) v ∧ ¬ wins N small (f v+1) v) ∧
      ∀ g, sparse N small g → ∀ v, f v ≤ g v := by
  let ex := fun v => existsFirst (loss v)
  let t := fun v => Classical.choose (ex v)
  have spec (v) : ¬ wins N small (t v) v ∧ ∀ m, m < t v → ¬ ¬ wins N small m v :=
    Classical.choose_spec (ex v)
  have pos (v) : 0 < t v := by
    apply Classical.byContradiction
    intro bad
    have eq : t v = 0 := by omega
    have fail := (spec v).1
    rw [eq] at fail
    exact fail True.intro
  let f := fun v => t v - 1
  have step (v) : t v = f v+1 := by
    have := pos v
    dsimp [f]
    omega
  have horizon (v) : wins N small (f v) v ∧ ¬ wins N small (f v+1) v := by
    constructor
    · apply Classical.byContradiction
      exact (spec v).2 (f v) (by have := step v; omega)
    · rw [← step]
      exact (spec v).1
  refine ⟨f,?_,horizon,fun g sg v => bounded sg (f v) v (horizon v).1⟩
  intro v
  apply Classical.byContradiction
  intro big
  apply (horizon v).2
  intro B few
  apply Classical.byContradiction
  intro no_move
  apply big
  apply down (B := B) _ few
  intro w hw
  apply Classical.byContradiction
  intro outside
  apply no_move
  refine ⟨w,hw.1,outside,?_⟩
  apply Classical.byContradiction
  apply (spec w).2
  have later : f v ≤ f w := hw.2
  have := step w
  omega

end SparseGame

#print axioms SparseGame.bounded
#print axioms SparseGame.least_sparse_rank
