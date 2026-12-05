import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
# Sequential composition of polynomial-time stack Turing machines

The machine, its simulation, its polynomial running-time proof, and its general
composition theorem are the work of Szymon Toruńczyk and GPT in `lax-218471`,
published under Apache-2.0 in `szymtor/compositional-polytime`, commit
`7fadbfd005b359a66ccc1165b2d1becddb2906b8`. The parent reduction by
@chenran818 identifies that work as a source for this step. This adaptation
specializes the proved theorem to a shared binary alphabet and the registered
input and output encodings. It combines the transitive implementation modules
and retains the definitions and proofs used by the specialization.

Source: https://github.com/szymtor/compositional-polytime/tree/7fadbfd005b359a66ccc1165b2d1becddb2906b8
License: https://www.apache.org/licenses/LICENSE-2.0
-/

-- Original module Lax218471.PolynomialTime
section

/-
---
title: Polynomial-time implementations of encoded functions and contracts
type: definition
---
Polynomial time is measured in the length of the specified input encoding.
An implementation contains an actual finite TM2 and a polynomial time bound.
A contract may restrict the valid inputs: callers must establish the contract
at every call. This permits direct use of algorithms whose correctness is
known only on well-formed encodings.
-/

namespace Lax218471.PolynomialTime

open Turing

/-- Existence of a finite machine computing an encoded function in polynomial time. -/
def Polytime {α β A B : Type} (ea : α → List A) (eb : β → List B) (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

/-- A finite machine and a time bound realizing every input/output pair of a contract. -/
structure Implementation {A : Type} (R : List A → List A → Prop) extends
    TM2ComputableAux A A where
  time : Polynomial ℕ
  correct : ∀ x y, R x y →
    Nonempty (TM2OutputsInTime tm (x.map inputAlphabet.symm)
      (some (y.map outputAlphabet.symm)) (time.eval x.length))

/-- The input/output relation of an encoded function. -/
def Graph {α β A : Type} (ea : α → List A) (eb : β → List A) (f : α → β)
    (x y : List A) : Prop := ∃ a, ea a = x ∧ eb (f a) = y

end Lax218471.PolynomialTime

end

-- Original module Lax218471.Subroutine
section

/-
---
title: Finite stack subroutines and their interfaces
type: definition
---
A subroutine has access to the caller's stacks and finite control, together
with a private finite collection of working stacks and private finite control.
At entry and return its private stacks are empty and its private control is
reset. Execution counts actual TM2 transitions. This interface makes repeated
calls and preservation of unrelated caller data explicit.
-/

namespace Lax218471.Subroutine

open Turing

/-- The data visible to a caller between subroutine calls. -/
structure Store {K : Type} (Γ : K → Type) (σ : Type) where
  state : σ
  stk : ∀ k, List (Γ k)

/-- An ordinary finite TM2 program with a private working region. -/
structure Routine {K : Type} (Γ : K → Type) (σ : Type) where
  W : Type
  [workEq : DecidableEq W]
  [workFin : Fintype W]
  Δ : W → Type
  τ : Type
  [stateFin : Fintype τ]
  initial : τ
  Label : Type
  [labelFin : Fintype Label]
  entry : Label
  code : Label → TM2.Stmt (Sum.elim Γ Δ) Label (σ × τ)

namespace Routine

variable {K σ : Type} {Γ : K → Type} (p : Routine Γ σ)

instance : DecidableEq p.W := p.workEq
instance : Fintype p.W := p.workFin
instance : Fintype p.τ := p.stateFin
instance : Fintype p.Label := p.labelFin

/-- A boundary configuration contains no private working data. -/
def boundary (l : Option p.Label) (s : Store Γ σ) :
    TM2.Cfg (Sum.elim Γ p.Δ) p.Label (σ × p.τ) where
  l := l
  var := (s.state, p.initial)
  stk := fun | .inl k => s.stk k | .inr _ => []

/-- Exact execution from a clean entry to a clean return. -/
def Executes [DecidableEq K] (s t : Store Γ σ) (n : ℕ) : Prop :=
  (fun c => c.bind (TM2.step p.code))^[n] (some (p.boundary (some p.entry) s)) =
    some (p.boundary none t)

end Routine
end Lax218471.Subroutine

end

-- Original module Lax218471.Programs
section

/-
---
title: Structured stack programs with black-box calls
type: definition
---
Programs use stack operations, finite control, sequencing, conditionals,
while loops, and calls to a fixed library of contracts. A call replaces one
stack with its result and preserves every other stack and the caller's control.
The execution relation records the number of source instructions and a bound
on all call argument and result lengths. In particular, a polynomial bound
on the number of iterations alone does not assert polynomial time.
-/

namespace Lax218471.Programs

open Subroutine

variable {K A σ I : Type}

/-- One local operation; the control type is finite when programs are compiled. -/
inductive Op (K A σ : Type)
  | push (k : K) (f : σ → A)
  | pop (k : K) (f : σ → Option A → σ)
  | peek (k : K) (f : σ → Option A → σ)
  | load (f : σ → σ)

/-- A finite program with named library calls. Loops retain their body as finite code. -/
inductive Program (K A σ I : Type)
  | atom (o : Op K A σ)
  | call (i : I) (port : K)
  | seq (p q : Program K A σ I)
  | branch (b : σ → Bool) (p q : Program K A σ I)
  | loop (b : σ → Bool) (p : Program K A σ I)

def Op.apply [DecidableEq K] (o : Op K A σ) (s : Store (fun _ : K => A) σ) :
    Store (fun _ : K => A) σ :=
  match o with
  | .push k f => ⟨s.state, Function.update s.stk k (f s.state :: s.stk k)⟩
  | .pop k f => ⟨f s.state (s.stk k).head?, Function.update s.stk k (s.stk k).tail⟩
  | .peek k f => ⟨f s.state (s.stk k).head?, s.stk⟩
  | .load f => ⟨f s.state, s.stk⟩

/-- Source execution, with a bound on the length of every argument and reply. -/
inductive Executes [DecidableEq K] (R : I → List A → List A → Prop) (size : ℕ) :
    Program K A σ I → Store (fun _ : K => A) σ → Store (fun _ : K => A) σ → ℕ → Prop
  | atom (o) (s) : Executes R size (.atom o) s (o.apply s) 1
  | call (i) (port) (s) (y) : R i (s.stk port) y →
      (s.stk port).length ≤ size → y.length ≤ size →
      Executes R size (.call i port) s ⟨s.state, Function.update s.stk port y⟩ 1
  | seq {p q s u t a b} : Executes R size p s u a → Executes R size q u t b →
      Executes R size (.seq p q) s t (a + b)
  | branch_true {p q s t a} {b : σ → Bool} : b s.state = true →
      Executes R size p s t a → Executes R size (.branch b p q) s t (a + 1)
  | branch_false {p q s t a} {b : σ → Bool} : b s.state = false →
      Executes R size q s t a → Executes R size (.branch b p q) s t (a + 1)
  | loop_false {p s} {b : σ → Bool} : b s.state = false →
      Executes R size (.loop b p) s s 1
  | loop_true {p s u t a c} {b : σ → Bool} : b s.state = true →
      Executes R size p s u a → Executes R size (.loop b p) u t c →
      Executes R size (.loop b p) s t (a + c + 1)

end Lax218471.Programs

end

-- Original module Lax218471.Substitution
section

namespace Lax218471.Substitution

open Subroutine Programs PolynomialTime

def ioStore {K A σ : Type} [DecidableEq K]
    (port : K) (initial : σ) (xs : List A) : Store (fun _ : K => A) σ :=
  ⟨initial, Function.update (fun _ => []) port xs⟩

end Lax218471.Substitution

end

-- Original module Lax218471Proofs.Runs
section

namespace Lax218471Proofs

/-- A finite run, recording the exact number of successful transitions. -/
inductive Runs {α : Type} (step : α → Option α) : α → α → ℕ → Prop
  | refl (a) : Runs step a a 0
  | cons {a b c n} : step a = some b → Runs step b c n → Runs step a c (n + 1)

namespace Runs

variable {α : Type} {step : α → Option α}

theorem trans {a b c : α} {m n : ℕ}
    (h : Runs step a b m) (h' : Runs step b c n) : Runs step a c (m + n) := by
  induction h with
  | refl => simpa using h'
  | cons hab _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cons hab (ih h')

theorem one {a b : α} (h : step a = some b) : Runs step a b 1 :=
  cons h (refl b)

theorem iterate {a b : α} {n : ℕ} (h : Runs step a b n) :
    (fun x => x.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hab _ ih => simpa [Function.iterate_succ_apply, hab] using ih

theorem iterate_none (n : ℕ) : (fun x => x.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply] using ih

theorem of_iterate {a b : α} {n : ℕ}
    (h : (fun x => x.bind step)^[n] (some a) = some b) : Runs step a b n := by
  induction n generalizing a with
  | zero => cases Option.some.inj h; exact .refl _
  | succ n ih =>
      rw [Function.iterate_succ_apply, Option.bind_some] at h
      cases hs : step a with
      | none =>
          rw [hs] at h
          simp [iterate_none] at h
      | some c => exact .cons hs (ih (by simpa [hs] using h))

end Runs
end Lax218471Proofs

end

-- Original module Lax218471Proofs.Embedding
section

namespace Lax218471Proofs

open Turing

variable {K J S V F L N : Type} {Γ : K → Type} {Δ : J → Type}

/-- A stack injection and a decomposition of the larger finite control into
the callee's control and an untouched frame. -/
structure Embedding (Γ : K → Type) (Δ : J → Type) (S V F : Type) where
  stack : K ↪ J
  symbol : ∀ k, Γ k ≃ Δ (stack k)
  state : V ≃ S × F

namespace Embedding

variable (e : Embedding Γ Δ S V F)

noncomputable def liftStacks (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (j : J) : List (Δ j) := by
  classical
  exact if h : ∃ k, e.stack k = j then
    let k := Classical.choose h
    (s k).map (fun a => cast (congrArg Δ (Classical.choose_spec h)) (e.symbol k a))
  else base j

theorem liftStacks_apply (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k)) (k : K) :
    e.liftStacks base s (e.stack k) = (s k).map (e.symbol k) := by
  classical
  unfold liftStacks
  rw [dif_pos ⟨k, rfl⟩]
  dsimp only
  have h : ∀ (a : K) (ha : e.stack a = e.stack k),
      (s a).map (fun b => cast (congrArg Δ ha) (e.symbol a b)) =
        (s k).map (e.symbol k) := by
    intro a ha
    have hak := e.stack.injective ha
    subst a
    rfl
  exact h _ (Classical.choose_spec (show ∃ a, e.stack a = e.stack k from ⟨k, rfl⟩))

theorem liftStacks_outside (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (j : J) (h : ∀ k, e.stack k ≠ j) : e.liftStacks base s j = base j := by
  classical
  simp [liftStacks, not_exists.mpr h]

theorem liftStacks_eq (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (target : ∀ j, List (Δ j))
    (hin : ∀ k, target (e.stack k) = (s k).map (e.symbol k))
    (hout : ∀ j, (∀ k, e.stack k ≠ j) → target j = base j) :
    e.liftStacks base s = target := by
  classical
  funext j
  by_cases h : ∃ k, e.stack k = j
  · obtain ⟨k, rfl⟩ := h
    exact (e.liftStacks_apply base s k).trans (hin k).symm
  · exact (e.liftStacks_outside base s j (not_exists.mp h)).trans
      (hout j (not_exists.mp h)).symm

theorem liftStacks_update [DecidableEq K] [DecidableEq J]
    (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k)) (k : K) (xs : List (Γ k)) :
    e.liftStacks base (Function.update s k xs) =
      Function.update (e.liftStacks base s) (e.stack k) (xs.map (e.symbol k)) := by
  classical
  funext j
  by_cases h : ∃ a, e.stack a = j
  · obtain ⟨a, rfl⟩ := h
    by_cases ha : a = k
    · subst a; simp [liftStacks_apply]
    · have hne : e.stack a ≠ e.stack k := fun h => ha (e.stack.injective h)
      simp [liftStacks_apply, Function.update_of_ne, ha, hne]
  · have hj : ∀ a, e.stack a ≠ j := not_exists.mp h
    have hne : j ≠ e.stack k := Ne.symm (hj k)
    simp [liftStacks_outside, hj, Function.update_of_ne, hne]

def stmt (label : L → N) (next : Option N) :
    TM2.Stmt Γ L S → TM2.Stmt Δ N V
  | .push k f q => .push (e.stack k) (fun v => e.symbol k (f (e.state v).1))
      (stmt label next q)
  | .peek k f q => .peek (e.stack k)
      (fun v a => e.state.symm (f (e.state v).1 (a.map (e.symbol k).symm), (e.state v).2))
      (stmt label next q)
  | .pop k f q => .pop (e.stack k)
      (fun v a => e.state.symm (f (e.state v).1 (a.map (e.symbol k).symm), (e.state v).2))
      (stmt label next q)
  | .load f q => .load (fun v => e.state.symm (f (e.state v).1, (e.state v).2))
      (stmt label next q)
  | .branch b p q => .branch (fun v => b (e.state v).1)
      (stmt label next p) (stmt label next q)
  | .goto f => .goto (fun v => label (f (e.state v).1))
  | .halt => match next with | none => .halt | some n => .goto (fun _ => n)

noncomputable def cfg (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (c : TM2.Cfg Γ L S) : TM2.Cfg Δ N V where
  l := c.l.elim next (fun l => some (label l))
  var := e.state.symm (c.var, frame)
  stk := e.liftStacks base c.stk

theorem stepAux [DecidableEq K] [DecidableEq J]
    (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k, List (Γ k)) :
    TM2.stepAux (e.stmt label next q) (e.state.symm (v, frame)) (e.liftStacks base s) =
      e.cfg label next frame base (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_update, liftStacks_apply] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_apply, List.head?_map, Option.map_map,
        Function.comp_def] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_apply, liftStacks_update, List.head?_map,
        List.map_tail, Option.map_map, Function.comp_def] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa [stmt, TM2.stepAux] using ih (f v) s
  | branch b p q ihp ihq =>
      cases hb : b v <;> simp [stmt, TM2.stepAux, hb, ihp, ihq]
  | goto f => simp [stmt, TM2.stepAux, cfg]
  | halt => cases next <;> rfl

theorem runs [DecidableEq K] [DecidableEq J]
    (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (small : L → TM2.Stmt Γ L S)
    (big : N → TM2.Stmt Δ N V)
    (hcode : ∀ l, big (label l) = e.stmt label next (small l))
    {a b : TM2.Cfg Γ L S} {n : ℕ} (h : Runs (TM2.step small) a b n) :
    Runs (TM2.step big) (e.cfg label next frame base a)
      (e.cfg label next frame base b) n := by
  induction h with
  | refl => exact .refl _
  | @cons a b c n hab hbc ih =>
      apply Runs.cons _ ih
      cases a with
      | mk l v s =>
          cases l with
          | none => simp [TM2.step] at hab
          | some l =>
              have hb : TM2.stepAux (small l) v s = b := Option.some.inj hab
              change some (TM2.stepAux (big (label l)) (e.state.symm (v, frame))
                (e.liftStacks base s)) = some (e.cfg label next frame base b)
              rw [hcode, e.stepAux, hb]

end Embedding
end Lax218471Proofs

end

-- Original module Lax218471Proofs.RoutineComposition
section

namespace Lax218471Proofs.RoutineComposition

open Turing Lax218471.Subroutine

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

theorem cfg_ext {J Λ S : Type} {A : J → Type} {c d : TM2.Cfg A Λ S}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

def left (p q : Routine Γ σ) :
    Embedding (Sum.elim Γ p.Δ) (Sum.elim Γ (Sum.elim p.Δ q.Δ))
      (σ × p.τ) (σ × (p.τ × q.τ)) q.τ where
  stack := ⟨fun | .inl k => .inl k | .inr w => .inr (.inl w), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  symbol := fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _
  state := (Equiv.prodAssoc σ p.τ q.τ).symm

def right (p q : Routine Γ σ) :
    Embedding (Sum.elim Γ q.Δ) (Sum.elim Γ (Sum.elim p.Δ q.Δ))
      (σ × q.τ) (σ × (p.τ × q.τ)) p.τ where
  stack := ⟨fun | .inl k => .inl k | .inr w => .inr (.inr w), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  symbol := fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _
  state :=
    { toFun := fun v => ((v.1, v.2.2), v.2.1)
      invFun := fun v => (v.1.1, (v.2, v.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def seq (p q : Routine Γ σ) : Routine Γ σ where
  W := p.W ⊕ q.W
  Δ := Sum.elim p.Δ q.Δ
  τ := p.τ × q.τ
  initial := (p.initial, q.initial)
  Label := p.Label ⊕ q.Label
  entry := .inl p.entry
  code := Sum.elim
    (fun l => (left p q).stmt Sum.inl (some (.inr q.entry)) (p.code l))
    (fun l => (right p q).stmt Sum.inr none (q.code l))

omit [DecidableEq K] in
theorem left_boundary (p q : Routine Γ σ) (l : Option p.Label) (s : Store Γ σ) :
    (left p q).cfg Sum.inl (some (.inr q.entry)) q.initial (fun _ => [])
      (p.boundary l s) =
    (seq p q).boundary (l.elim (some (.inr q.entry)) (fun l => some (.inl l))) s := by
  apply cfg_ext
  · rfl
  · rfl
  apply Embedding.liftStacks_eq
  · intro k
    cases k with
    | inl k => change s.stk k = (s.stk k).map id; simp
    | inr _ => rfl
  · intro j hj
    cases j with
    | inl k => exact False.elim (hj (.inl k) rfl)
    | inr w =>
        cases w with
        | inl w => exact False.elim (hj (.inr w) rfl)
        | inr w => rfl

omit [DecidableEq K] in
theorem right_boundary (p q : Routine Γ σ) (l : Option q.Label) (s : Store Γ σ) :
    (right p q).cfg Sum.inr none p.initial (fun _ => []) (q.boundary l s) =
    (seq p q).boundary (l.map Sum.inr) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  apply Embedding.liftStacks_eq
  · intro k
    cases k with
    | inl k => change s.stk k = (s.stk k).map id; simp
    | inr _ => rfl
  · intro j hj
    cases j with
    | inl k => exact False.elim (hj (.inl k) rfl)
    | inr w =>
        cases w with
        | inl w => rfl
        | inr w => exact False.elim (hj (.inr w) rfl)

theorem seq_executes (p q : Routine Γ σ) {s u t : Store Γ σ} {m n : ℕ}
    (hp : p.Executes s u m) (hq : q.Executes u t n) :
    (seq p q).Executes s t (m + n) := by
  have hp' := (left p q).runs Sum.inl (some (.inr q.entry)) q.initial
    (fun _ => []) p.code (seq p q).code (fun _ => rfl) (Runs.of_iterate hp)
  have hq' := (right p q).runs Sum.inr none p.initial
    (fun _ => []) q.code (seq p q).code (fun _ => rfl) (Runs.of_iterate hq)
  rw [left_boundary, left_boundary] at hp'
  rw [right_boundary, right_boundary] at hq'
  exact (hp'.trans hq').iterate

end Lax218471Proofs.RoutineComposition

end

-- Original module Lax218471Proofs.Atom
section

namespace Lax218471Proofs.Atom

open Turing Lax218471.Subroutine Lax218471.Programs RoutineComposition

variable {K A σ : Type} [DecidableEq K]

def stmt (o : Op K A σ) :
    TM2.Stmt (Sum.elim (fun _ : K => A) (fun _ : Empty => A)) Unit (σ × Unit) :=
  match o with
  | .push k f => .push (.inl k) (fun v => f v.1) .halt
  | .pop k f => .pop (.inl k) (fun v a => (f v.1 a, ())) .halt
  | .peek k f => .peek (.inl k) (fun v a => (f v.1 a, ())) .halt
  | .load f => .load (fun v => (f v.1, ())) .halt

def routine (o : Op K A σ) : Routine (fun _ : K => A) σ where
  W := Empty
  Δ := fun _ => A
  τ := Unit
  initial := ()
  Label := Unit
  entry := ()
  code _ := stmt o

theorem executes (o : Op K A σ) (s : Store (fun _ : K => A) σ) :
    (routine o).Executes s (o.apply s) 1 := by
  apply Runs.iterate
  apply Runs.one
  change some (TM2.stepAux (stmt o) (s.state, ())
    ((routine o).boundary (some ()) s).stk) = some ((routine o).boundary none (o.apply s))
  congr 1
  cases o with
  | push k f =>
      apply cfg_ext
      · rfl
      · rfl
      · funext j
        cases j with
        | inl j =>
            by_cases h : j = k
            · subst j
              simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine]
              exact Function.update_self
                (β := fun z : K ⊕ Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)) _ _ _
            · simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine, h]
              have hj : (Sum.inl j : K ⊕ Empty) ≠ Sum.inl k := fun he => h (Sum.inl.inj he)
              exact Function.update_of_ne
                (β := fun z : K ⊕ Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)) hj _ _
        | inr j => exact j.elim
  | pop k f =>
      apply cfg_ext
      · rfl
      · rfl
      · funext j
        cases j with
        | inl j =>
            by_cases h : j = k
            · subst j
              simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine]
              exact Function.update_self
                (β := fun z : K ⊕ Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)) _ _ _
            · simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine, h]
              have hj : (Sum.inl j : K ⊕ Empty) ≠ Sum.inl k := fun he => h (Sum.inl.inj he)
              exact Function.update_of_ne
                (β := fun z : K ⊕ Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)) hj _ _
        | inr j => exact j.elim
  | peek k f => rfl
  | load f => rfl

end Lax218471Proofs.Atom

end

-- Original module Lax218471Proofs.RoutineControl
section

namespace Lax218471Proofs.RoutineControl

open Turing Lax218471.Subroutine RoutineComposition

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

def identity {J S : Type} (A : J → Type) : Embedding A A S S Unit where
  stack := Function.Embedding.refl J
  symbol _ := Equiv.refl _
  state :=
    { toFun := fun v => (v, ())
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨v, u⟩; cases u; rfl }

def loop (b : σ → Bool) (p : Routine Γ σ) : Routine Γ σ where
  W := p.W
  Δ := p.Δ
  τ := p.τ
  initial := p.initial
  Label := Option p.Label
  entry := none
  code := fun
    | none => .branch (fun v => b v.1) (.goto (fun _ => some p.entry)) .halt
    | some l => (identity (Sum.elim Γ p.Δ)).stmt some (some none) (p.code l)

omit [DecidableEq K] in
theorem loop_boundary (b : σ → Bool) (p : Routine Γ σ)
    (l : Option p.Label) (s : Store Γ σ) :
    (identity (Sum.elim Γ p.Δ)).cfg some (some none) () (fun _ => [])
      (p.boundary l s) =
    (loop b p).boundary (some l) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k =>
          change s.stk k = (s.stk k).map (Equiv.refl _)
          exact (List.map_id _).symm
      | inr _ => rfl
    · intro j hj; exact False.elim (hj j rfl)

theorem loop_body (b : σ → Bool) (p : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : p.Executes s t n) :
    Runs (TM2.step (loop b p).code)
      ((loop b p).boundary (some (some p.entry)) s)
      ((loop b p).boundary (some none) t) n := by
  have hh := (identity (Sum.elim Γ p.Δ)).runs some (some none) () (fun _ => [])
    p.code (loop b p).code (fun _ => rfl) (Runs.of_iterate h)
  rw [loop_boundary, loop_boundary] at hh
  exact hh

theorem loop_false (b : σ → Bool) (p : Routine Γ σ) (s : Store Γ σ)
    (h : b s.state = false) : (loop b p).Executes s s 1 := by
  apply Runs.iterate
  apply Runs.one
  simp [loop, Routine.boundary, TM2.step, TM2.stepAux, h]

theorem loop_true (b : σ → Bool) (p : Routine Γ σ) {s u t : Store Γ σ} {m n : ℕ}
    (h : b s.state = true) (hp : p.Executes s u m) (hq : (loop b p).Executes u t n) :
    (loop b p).Executes s t (m + n + 1) := by
  have hstart : Runs (TM2.step (loop b p).code)
      ((loop b p).boundary (some none) s)
      ((loop b p).boundary (some (some p.entry)) s) 1 := by
    apply Runs.one
    simp [loop, Routine.boundary, TM2.step, TM2.stepAux, h]
  have hh := hstart.trans ((loop_body b p hp).trans (Runs.of_iterate hq))
  unfold Routine.Executes
  convert hh.iterate using 1
  simp only [loop, Nat.add_assoc, Nat.add_comm]

def branch (b : σ → Bool) (p q : Routine Γ σ) : Routine Γ σ where
  W := p.W ⊕ q.W
  Δ := Sum.elim p.Δ q.Δ
  τ := p.τ × q.τ
  initial := (p.initial, q.initial)
  Label := Option (p.Label ⊕ q.Label)
  entry := none
  code := fun
    | none => .branch (fun v => b v.1)
        (.goto (fun _ => some (.inl p.entry))) (.goto (fun _ => some (.inr q.entry)))
    | some (.inl l) => (left p q).stmt (some ∘ Sum.inl) none (p.code l)
    | some (.inr l) => (right p q).stmt (some ∘ Sum.inr) none (q.code l)

omit [DecidableEq K] in
theorem branch_left_boundary (b : σ → Bool) (p q : Routine Γ σ)
    (l : Option p.Label) (s : Store Γ σ) :
    (left p q).cfg (some ∘ Sum.inl) none q.initial (fun _ => []) (p.boundary l s) =
    (branch b p q).boundary (l.map (some ∘ Sum.inl)) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k => change s.stk k = (s.stk k).map id; simp
      | inr _ => rfl
    · intro j hj
      cases j with
      | inl k => exact False.elim (hj (.inl k) rfl)
      | inr w =>
          cases w with
          | inl w => exact False.elim (hj (.inr w) rfl)
          | inr w => rfl

omit [DecidableEq K] in
theorem branch_right_boundary (b : σ → Bool) (p q : Routine Γ σ)
    (l : Option q.Label) (s : Store Γ σ) :
    (right p q).cfg (some ∘ Sum.inr) none p.initial (fun _ => []) (q.boundary l s) =
    (branch b p q).boundary (l.map (some ∘ Sum.inr)) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k => change s.stk k = (s.stk k).map id; simp
      | inr _ => rfl
    · intro j hj
      cases j with
      | inl k => exact False.elim (hj (.inl k) rfl)
      | inr w =>
          cases w with
          | inl w => rfl
          | inr w => exact False.elim (hj (.inr w) rfl)

theorem branch_true (b : σ → Bool) (p q : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : b s.state = true) (hp : p.Executes s t n) :
    (branch b p q).Executes s t (n + 1) := by
  have hh := (left p q).runs (some ∘ Sum.inl) none q.initial (fun _ => [])
    p.code (branch b p q).code (fun _ => rfl) (Runs.of_iterate hp)
  rw [branch_left_boundary, branch_left_boundary] at hh
  have hstart : Runs (TM2.step (branch b p q).code)
      ((branch b p q).boundary (some none) s)
      ((branch b p q).boundary (some (some (.inl p.entry))) s) 1 := by
    apply Runs.one
    simp [branch, Routine.boundary, TM2.step, TM2.stepAux, h]
  unfold Routine.Executes
  convert (hstart.trans hh).iterate using 1 <;> simp only [branch, Nat.add_comm, Option.map_none]

theorem branch_false (b : σ → Bool) (p q : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : b s.state = false) (hq : q.Executes s t n) :
    (branch b p q).Executes s t (n + 1) := by
  have hh := (right p q).runs (some ∘ Sum.inr) none p.initial (fun _ => [])
    q.code (branch b p q).code (fun _ => rfl) (Runs.of_iterate hq)
  rw [branch_right_boundary, branch_right_boundary] at hh
  have hstart : Runs (TM2.step (branch b p q).code)
      ((branch b p q).boundary (some none) s)
      ((branch b p q).boundary (some (some (.inr q.entry))) s) 1 := by
    apply Runs.one
    simp [branch, Routine.boundary, TM2.step, TM2.stepAux, h]
  unfold Routine.Executes
  convert (hstart.trans hh).iterate using 1 <;> simp only [branch, Nat.add_comm, Option.map_none]

end Lax218471Proofs.RoutineControl

end

-- Original module Lax218471Proofs.Transfer
section

namespace Lax218471Proofs.Transfer

open Turing RoutineComposition

variable {J S F A L : Type} {Δ : J → Type} [DecidableEq J] [Inhabited A]

def jump (next : Option L) : TM2.Stmt Δ L S :=
  match next with | none => .halt | some l => .goto (fun _ => l)

def stmt (reg : S ≃ F × Option A) (src dst : J)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L) :
    TM2.Stmt Δ L S :=
  .peek src (fun v a => reg.symm ((reg v).1, a.map read))
    (.branch (fun v => (reg v).2.isSome)
      (.pop src (fun v _ => v)
        (.push dst (fun v => write ((reg v).2.getD default)) (.goto (fun _ => self))))
      (jump next))

def data (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : ∀ j, List (Δ j) :=
  Function.update (Function.update base src xs) dst ys

theorem data_src (base : ∀ j, List (Δ j)) (src dst : J) (hne : src ≠ dst)
    (xs : List (Δ src)) (ys : List (Δ dst)) : data base src dst xs ys src = xs := by
  simp [data, hne]

theorem data_dst (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : data base src dst xs ys dst = ys := by
  simp [data]

theorem update_src (base : ∀ j, List (Δ j)) (src dst : J) (hne : src ≠ dst)
    (xs zs : List (Δ src)) (ys : List (Δ dst)) :
    Function.update (data base src dst xs ys) src zs = data base src dst zs ys := by
  funext j
  by_cases hs : j = src
  · subst j; simp [data, hne]
  · by_cases hd : j = dst
    · subst j; simp [data, Ne.symm hne]
    · simp [data, hs, hd]

theorem update_dst (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys zs : List (Δ dst)) :
    Function.update (data base src dst xs ys) dst zs = data base src dst xs zs := by
  simp [data]

def cfg (reg : S ≃ F × Option A) (src dst : J) (base : ∀ j, List (Δ j))
    (l : Option L) (frame : F) (scratch : Option A)
    (xs : List (Δ src)) (ys : List (Δ dst)) : TM2.Cfg Δ L S :=
  ⟨l, reg.symm (frame, scratch), data base src dst xs ys⟩

theorem step_nil (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A) (ys : List (Δ dst)) :
    TM2.stepAux (stmt reg src dst read write self next)
      (reg.symm (frame, scratch)) (data base src dst [] ys) =
      cfg reg src dst base next frame none [] ys := by
  cases next <;> simp [stmt, TM2.stepAux, data_src, hne, jump, cfg]

theorem step_cons (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A)
    (x : Δ src) (xs : List (Δ src)) (ys : List (Δ dst)) :
    TM2.stepAux (stmt reg src dst read write self next)
      (reg.symm (frame, scratch)) (data base src dst (x :: xs) ys) =
      cfg reg src dst base (some self) frame (some (read x)) xs (write (read x) :: ys) := by
  simp [stmt, TM2.stepAux, data_src, data_dst, update_src, update_dst, hne, cfg]

theorem runs (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (code : L → TM2.Stmt Δ L S) (hcode : code self = stmt reg src dst read write self next)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A)
    (xs : List (Δ src)) (ys : List (Δ dst)) :
    Runs (TM2.step code) (cfg reg src dst base (some self) frame scratch xs ys)
      (cfg reg src dst base next frame none [] ((xs.map (write ∘ read)).reverse ++ ys))
      (xs.length + 1) := by
  induction xs generalizing scratch ys with
  | nil =>
      apply Runs.one
      simp only [cfg, TM2.step, hcode]
      congr 1
      exact step_nil reg src dst hne read write self next base frame scratch ys
  | cons x xs ih =>
      have hs : TM2.step code (cfg reg src dst base (some self) frame scratch (x :: xs) ys) =
          some (cfg reg src dst base (some self) frame (some (read x)) xs (write (read x) :: ys)) := by
        simp only [cfg, TM2.step, hcode]
        congr 1
        exact step_cons reg src dst hne read write self next base frame scratch x xs ys
      have hh := Runs.cons hs (ih (some (read x)) (write (read x) :: ys))
      simpa [List.reverse_cons, List.append_assoc] using hh

end Lax218471Proofs.Transfer

end

-- Original module Lax218471Proofs.Call
section

namespace Lax218471Proofs.Call

open Turing Lax218471.Subroutine RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype A] [Inhabited A]

inductive Phase | inputReverse | inputRestore | outputReverse | outputRestore
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.inputReverse, .inputRestore, .outputReverse, .outputRestore}
  complete ph := by cases ph <;> decide

abbrev Work (m : TM2ComputableAux A A) := Unit ⊕ m.tm.K
abbrev Alphabet (m : TM2ComputableAux A A) : K ⊕ Work m → Type :=
  Sum.elim (fun _ => A) (Sum.elim (fun _ => A) m.tm.Γ)
abbrev Control (m : TM2ComputableAux A A) := σ × (m.tm.σ × Option A)
abbrev Label (m : TM2ComputableAux A A) := Phase ⊕ m.tm.Λ

def register (m : TM2ComputableAux A A) : Control (σ := σ) m ≃ (σ × m.tm.σ) × Option A :=
  (Equiv.prodAssoc σ m.tm.σ (Option A)).symm

def embedding (m : TM2ComputableAux A A) :
    Embedding m.tm.Γ (Alphabet (K := K) m) m.tm.σ (Control (σ := σ) m) (σ × Option A) where
  stack := ⟨fun k => .inr (.inr k), by intro a b h; simpa using h⟩
  symbol _ := Equiv.refl _
  state :=
    { toFun := fun v => (v.2.1, (v.1, v.2.2))
      invFun := fun v => (v.2.1, (v.1, v.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def code (m : TM2ComputableAux A A) (port : K) :
    Label m → TM2.Stmt (Alphabet (K := K) m) (Label m) (Control (σ := σ) m)
  | .inl .inputReverse => Transfer.stmt (register m) (.inl port) (.inr (.inl ()))
      id id (.inl .inputReverse) (some (.inl .inputRestore))
  | .inl .inputRestore => Transfer.stmt (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀))
      id m.inputAlphabet.symm (.inl .inputRestore) (some (.inr m.tm.main))
  | .inl .outputReverse => Transfer.stmt (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ()))
      m.outputAlphabet id (.inl .outputReverse) (some (.inl .outputRestore))
  | .inl .outputRestore => Transfer.stmt (register m) (.inr (.inl ())) (.inl port)
      id id (.inl .outputRestore) none
  | .inr l => (embedding m).stmt Sum.inr (some (.inl .outputReverse)) (m.tm.m l)

def routine (m : TM2ComputableAux A A) (port : K) : Routine (fun _ : K => A) σ := by
  letI := m.tm.kFin
  letI := m.tm.σFin
  letI := m.tm.ΛFin
  exact
    { W := Work m
      Δ := Sum.elim (fun _ => A) m.tm.Γ
      τ := m.tm.σ × Option A
      initial := (m.tm.initialState, none)
      Label := Label m
      entry := .inl .inputReverse
      code := code m port }

def base (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ) :
    ∀ j, List (Alphabet (K := K) m j)
  | .inl k => s.stk k
  | .inr _ => []

def clear (port : K) (s : Store (fun _ : K => A) σ) : Store (fun _ : K => A) σ :=
  ⟨s.state, Function.update s.stk port []⟩

def inputCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs ys : List A) : TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inl port) (.inr (.inl ())) (base m s)
    l (s.state, m.tm.initialState) none xs ys

def loadCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs : List A) (ys : List (m.tm.Γ m.tm.k₀)) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

def unloadCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs : List (m.tm.Γ m.tm.k₁)) (ys : List A) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

def outputCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs ys : List A) : TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inl ())) (.inl port) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

theorem entry_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ) :
    (routine m port).boundary (some (routine m port).entry) s =
      inputCfg m port s (some (.inl .inputReverse)) (s.stk port) [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    change base m s j =
      Transfer.data (base m s) (.inl port) (.inr (.inl ())) (s.stk port) [] j
    unfold Transfer.data
    simp only [Function.update]
    unfold base
    cases j with
    | inl k => by_cases h : k = port <;> simp_all
    | inr w =>
      cases w with
      | inl u => cases u; simp
      | inr k => simp

theorem input_join (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List A) :
    inputCfg m port s (some (.inl .inputRestore)) [] xs =
      loadCfg m port s (some (.inl .inputRestore)) xs [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    change Transfer.data (base m s) (.inl port) (.inr (.inl ())) [] xs j =
      Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) xs [] j
    unfold Transfer.data clear
    simp only [Function.update]
    unfold base
    cases j with
    | inl k => by_cases h : k = port <;> simp_all
    | inr w =>
      cases w with
      | inl u => cases u; simp
      | inr k => by_cases h : k = m.tm.k₀ <;> simp_all

theorem output_join (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List A) :
    unloadCfg m port s (some (.inl .outputRestore)) [] xs =
      outputCfg m port s (some (.inl .outputRestore)) xs [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    change Transfer.data (base m (clear port s)) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) [] xs j =
      Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inl port) xs [] j
    unfold Transfer.data clear
    simp only [Function.update]
    unfold base
    cases j with
    | inl k => by_cases h : k = port <;> simp_all
    | inr w =>
      cases w with
      | inl u => cases u; simp
      | inr k => by_cases h : k = m.tm.k₁ <;> simp_all

theorem return_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (ys : List A) :
    outputCfg m port s none [] ys =
      (routine m port).boundary none ⟨s.state, Function.update s.stk port ys⟩ := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    change Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inl port) [] ys j =
      base m ⟨s.state, Function.update s.stk port ys⟩ j
    unfold Transfer.data clear
    simp only [Function.update]
    unfold base
    cases j with
    | inl k => by_cases h : k = port <;> simp_all
    | inr w =>
      cases w with
      | inl u => cases u; simp
      | inr k => simp

end Lax218471Proofs.Call

end
-- Original module Lax218471Proofs.CallSimulation
section

namespace Lax218471Proofs.Call

open Turing Lax218471.Subroutine RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype A] [Inhabited A]

def combined (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (c : m.tm.Cfg) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) where
  l := l
  var := (s.state, (c.var, none))
  stk := fun
    | .inl k => s.stk k
    | .inr (.inl _) => []
    | .inr (.inr k) => c.stk k

omit [DecidableEq K] [Fintype A] [Inhabited A] in
theorem embedding_cfg (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ)
    (c : m.tm.Cfg) :
    (embedding m).cfg Sum.inr (some (.inl .outputReverse)) (s.state, none) (base m s) c =
      combined m s (c.l.elim (some (.inl .outputReverse)) (fun l => some (.inr l))) c := by
  apply cfg_ext
  · rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      change c.stk k = (c.stk k).map id
      simp
    · intro j hj
      cases j with
      | inl k => rfl
      | inr w =>
          cases w with
          | inl u => rfl
          | inr k => exact False.elim (hj k rfl)

theorem load_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List (m.tm.Γ m.tm.k₀)) :
    loadCfg m port s (some (.inr m.tm.main)) [] xs =
      combined m (clear port s) (some (.inr m.tm.main)) (initList m.tm xs) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        simp [loadCfg, Transfer.cfg, Transfer.data, combined]
        rw [Function.update_of_ne (show (.inl k : K ⊕ Work m) ≠ (.inr (.inr m.tm.k₀) : K ⊕ Work m) by simp),
          Function.update_of_ne (show (.inl k : K ⊕ Work m) ≠ (.inr (.inl ()) : K ⊕ Work m) by simp)]
    | inr w =>
        cases w with
        | inl u =>
            cases u
            simp [loadCfg, Transfer.cfg, Transfer.data, combined]
            rw [Function.update_of_ne (show (.inr (.inl ()) : K ⊕ Work m) ≠ (.inr (.inr m.tm.k₀) : K ⊕ Work m) by simp), Function.update_self]
        | inr k =>
            by_cases h : k = m.tm.k₀
            · subst k
              simp [loadCfg, Transfer.cfg, Transfer.data, combined, initList]
              rw [Function.update_self]
            · simp [loadCfg, Transfer.cfg, Transfer.data, combined, initList, h]
              rw [Function.update_of_ne (show (.inr (.inr k) : K ⊕ Work m) ≠ (.inr (.inr m.tm.k₀) : K ⊕ Work m) by simpa using h),
                Function.update_of_ne (show (.inr (.inr k) : K ⊕ Work m) ≠ (.inr (.inl ()) : K ⊕ Work m) by simp)]

theorem unload_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (ys : List (m.tm.Γ m.tm.k₁)) :
    unloadCfg m port s (some (.inl .outputReverse)) ys [] =
      combined m (clear port s) (some (.inl .outputReverse)) (haltList m.tm ys) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        simp [unloadCfg, Transfer.cfg, Transfer.data, combined]
        rw [Function.update_of_ne (show (.inl k : K ⊕ Work m) ≠ (.inr (.inl ()) : K ⊕ Work m) by simp),
          Function.update_of_ne (show (.inl k : K ⊕ Work m) ≠ (.inr (.inr m.tm.k₁) : K ⊕ Work m) by simp)]
    | inr w =>
        cases w with
        | inl u =>
            cases u
            simp [unloadCfg, Transfer.cfg, Transfer.data, combined]
            rw [Function.update_self]
        | inr k =>
            by_cases h : k = m.tm.k₁
            · subst k
              simp [unloadCfg, Transfer.cfg, Transfer.data, combined, haltList]
              rw [Function.update_of_ne (show (.inr (.inr m.tm.k₁) : K ⊕ Work m) ≠ (.inr (.inl ()) : K ⊕ Work m) by simp), Function.update_self]
            · simp [unloadCfg, Transfer.cfg, Transfer.data, combined, haltList, h]
              rw [Function.update_of_ne (show (.inr (.inr k) : K ⊕ Work m) ≠ (.inr (.inl ()) : K ⊕ Work m) by simp),
                Function.update_of_ne (show (.inr (.inr k) : K ⊕ Work m) ≠ (.inr (.inr m.tm.k₁) : K ⊕ Work m) by simpa using h)]

theorem callee_runs (m : TM2ComputableAux A A) (port : K)
    (s : Store (fun _ : K => A) σ) (xs : List (m.tm.Γ m.tm.k₀))
    (ys : List (m.tm.Γ m.tm.k₁)) (n : ℕ)
    (h : Runs m.tm.step (initList m.tm xs) (haltList m.tm ys) n) :
    Runs (TM2.step (code m port))
      (loadCfg m port s (some (.inr m.tm.main)) [] xs)
      (unloadCfg m port s (some (.inl .outputReverse)) ys []) n := by
  have hh := (embedding m).runs Sum.inr (some (.inl .outputReverse))
    (s.state, none) (base m (clear port s)) m.tm.m (code m port) (fun _ => rfl) h
  have he : s.state = (clear port s).state := rfl
  rw [he, embedding_cfg, embedding_cfg] at hh
  rw [load_eq, unload_eq]
  exact hh

/-- A call uses the callee's exact run plus four linear transfers. Every
other caller stack and the caller's finite state are preserved. -/
theorem executes (m : TM2ComputableAux A A) (port : K)
    (s : Store (fun _ : K => A) σ) (ys : List A) (n : ℕ)
    (h : Runs m.tm.step (initList m.tm ((s.stk port).map m.inputAlphabet.symm))
      (haltList m.tm (ys.map m.outputAlphabet.symm)) n) :
    (routine m port).Executes s ⟨s.state, Function.update s.stk port ys⟩
      (n + 2 * (s.stk port).length + 2 * ys.length + 4) := by
  have h₁ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inl port) (.inr (.inl ())) (by simp)
    id id (.inl .inputReverse) (some (.inl .inputRestore)) (code m port) rfl
    (base m s) (s.state, m.tm.initialState) none (s.stk port) []
  change Runs (TM2.step (code m port))
    (inputCfg m port s (some (.inl .inputReverse)) (s.stk port) [])
    (inputCfg m port s (some (.inl .inputRestore)) []
      (((s.stk port).map (id ∘ id)).reverse ++ ([] : List A))) ((s.stk port).length + 1) at h₁
  simp only [Function.comp_id, List.map_id, List.append_nil, input_join] at h₁
  have h₂ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) (by simp)
    id m.inputAlphabet.symm (.inl .inputRestore) (some (.inr m.tm.main)) (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none (s.stk port).reverse []
  change Runs (TM2.step (code m port))
    (loadCfg m port s (some (.inl .inputRestore)) (s.stk port).reverse [])
    (loadCfg m port s (some (.inr m.tm.main)) []
      ((((s.stk port).reverse).map (m.inputAlphabet.symm ∘ id)).reverse ++ ([] : List (m.tm.Γ m.tm.k₀))))
    ((s.stk port).reverse.length + 1) at h₂
  simp only [Function.comp_id, List.map_reverse, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h₂
  have h₃ := callee_runs m port s _ _ n h
  have h₄ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) (by simp)
    m.outputAlphabet id (.inl .outputReverse) (some (.inl .outputRestore)) (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none (ys.map m.outputAlphabet.symm) []
  change Runs (TM2.step (code m port))
    (unloadCfg m port s (some (.inl .outputReverse)) (ys.map m.outputAlphabet.symm) [])
    (unloadCfg m port s (some (.inl .outputRestore)) []
      (((ys.map m.outputAlphabet.symm).map (id ∘ m.outputAlphabet)).reverse ++ ([] : List A)))
    ((ys.map m.outputAlphabet.symm).length + 1) at h₄
  simp only [List.map_map, Equiv.apply_symm_apply, Function.comp_def,
    List.map_id_fun, List.append_nil, List.length_map, output_join] at h₄
  have h₅ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inl ())) (.inl port) (by simp)
    id id (.inl .outputRestore) none (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none ys.reverse []
  change Runs (TM2.step (code m port))
    (outputCfg m port s (some (.inl .outputRestore)) ys.reverse [])
    (outputCfg m port s none [] ((ys.reverse.map (id ∘ id)).reverse ++ ([] : List A)))
    (ys.reverse.length + 1) at h₅
  simp only [Function.comp_id, List.map_id, List.reverse_reverse, List.append_nil,
    List.length_reverse, return_eq] at h₅
  have hh := h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  rw [← entry_eq] at hh
  have htime : (s.stk port).length + 1 + ((s.stk port).length + 1 +
      (n + (ys.length + 1 + (ys.length + 1)))) =
      n + 2 * (s.stk port).length + 2 * ys.length + 4 := by omega
  rw [htime] at hh
  exact hh.iterate

end Lax218471Proofs.Call

end

-- Original module Lax218471Proofs.PolynomialBounds
section

namespace Lax218471Proofs.PolynomialBounds

/-- Natural-coefficient polynomial bounds are monotone on natural inputs. -/
theorem eval_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial d c =>
      simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

end Lax218471Proofs.PolynomialBounds

end

-- Original module Lax218471Proofs.Compiler
section

namespace Lax218471Proofs.Compiler

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime Polynomial

variable {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
variable {R : I → List A → List A → Prop} (lib : ∀ i, Implementation (R i))

noncomputable def routine : Program K A σ I → Routine (fun _ : K => A) σ
  | .atom o => Atom.routine o
  | .call i port => Call.routine (lib i).toTM2ComputableAux port
  | .seq p q => RoutineComposition.seq (routine p) (routine q)
  | .branch b p q => RoutineControl.branch b (routine p) (routine q)
  | .loop b p => RoutineControl.loop b (routine p)

noncomputable def overhead : Program K A σ I → Polynomial ℕ
  | .atom _ => 1
  | .call i _ => (lib i).time + 4 * X + 4
  | .seq p q => overhead p + overhead q
  | .branch _ p q => overhead p + overhead q + 1
  | .loop _ p => overhead p + 1

theorem correct {p : Program K A σ I} {size n : ℕ} {s t : Store (fun _ : K => A) σ}
    (h : Executes R size p s t n) :
    ∃ m ≤ n * (overhead lib p).eval size, (routine lib p).Executes s t m := by
  induction h with
  | atom o s => exact ⟨1, by simp [overhead], Atom.executes o s⟩
  | call i port s y hr hx hy =>
      obtain ⟨htm⟩ := (lib i).correct (s.stk port) y hr
      have hrun := Call.executes (lib i).toTM2ComputableAux port s y htm.steps
        (Runs.of_iterate htm.evals_in_steps)
      refine ⟨_, ?_, hrun⟩
      have ht := htm.steps_le_m
      have hp := PolynomialBounds.eval_mono (lib i).time hx
      simp only [overhead, one_mul, eval_add, eval_mul, eval_ofNat, eval_X]
      omega
  | @seq p q s u t a b hp hq ihp ihq =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrq⟩ := ihq
      refine ⟨m + n, ?_, RoutineComposition.seq_executes _ _ hrp hrq⟩
      simp only [overhead, eval_add]
      nlinarith
  | @branch_true p q s t a b hb hp ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_true b _ _ hb hr⟩
      simp only [overhead, eval_add, eval_one]
      nlinarith
  | @branch_false p q s t a b hb hq ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_false b _ _ hb hr⟩
      simp only [overhead, eval_add, eval_one]
      nlinarith
  | loop_false hb =>
      refine ⟨1, ?_, RoutineControl.loop_false _ _ _ hb⟩
      simp [overhead]
  | @loop_true p s u t a c b hb hp hloop ihp ihloop =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrloop⟩ := ihloop
      refine ⟨m + n + 1, ?_, RoutineControl.loop_true b _ hb hrp hrloop⟩
      simp only [overhead, eval_add, eval_one] at hn ⊢
      nlinarith

end Lax218471Proofs.Compiler

end

-- Original module Lax218471Proofs.RoutineMachine
section

namespace Lax218471Proofs.RoutineMachine

open Turing Lax218471.Subroutine Lax218471.Substitution RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype K] [Fintype A] [Fintype σ]

def machine (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) : FinTM2 where
  K := K ⊕ r.W
  k₀ := .inl input
  k₁ := .inl output
  Γ := Sum.elim (fun _ => A) r.Δ
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := r.Label
  main := r.entry
  σ := σ × r.τ
  initialState := (initial, r.initial)
  m := r.code

theorem init_eq (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) (xs : List A) :
    initList (machine r input output initial) xs =
      r.boundary (some r.entry) (ioStore input initial xs) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = input
        · subst k
          simp [initList, machine, Routine.boundary, ioStore]
          rfl
        · simp [initList, machine, Routine.boundary, ioStore, h]
    | inr w => simp [initList, machine, Routine.boundary]

theorem halt_eq (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) (ys : List A) :
    haltList (machine r input output initial) ys =
      r.boundary none (ioStore output initial ys) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = output
        · subst k
          simp [haltList, machine, Routine.boundary, ioStore]
          rfl
        · simp [haltList, machine, Routine.boundary, ioStore, h]
    | inr w => simp [haltList, machine, Routine.boundary]

theorem outputs (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ)
    (xs ys : List A) (n : ℕ)
    (h : r.Executes (ioStore input initial xs) (ioStore output initial ys) n) :
    Nonempty (TM2OutputsInTime (machine r input output initial) xs (some ys) n) := by
  refine ⟨⟨⟨n, ?_⟩, le_rfl⟩⟩
  change (fun c => c.bind (machine r input output initial).step)^[n]
    (some (initList (machine r input output initial) xs)) =
      some (haltList (machine r input output initial) ys)
  rw [init_eq, halt_eq]
  exact h

end Lax218471Proofs.RoutineMachine

end

-- Original module Lax218471Proofs.Substitution
section

namespace Lax218471Proofs.Substitution

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Polynomial

/--
---
conclusion: Lax218471.Substitution.compile
---
-/
theorem compile {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I) :
    ∃ (r : Routine (fun _ : K => A) σ) (overhead : Polynomial ℕ),
      ∀ size s t n, Executes R size p s t n →
        ∃ m ≤ n * overhead.eval size, r.Executes s t m := by
  let lib := fun i => Classical.choice (library i)
  exact ⟨Compiler.routine lib p, Compiler.overhead lib p, fun _ _ _ _ h => Compiler.correct lib h⟩

/--
---
conclusion: Lax218471.Substitution.polytime
---
-/
theorem polytime {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    [Fintype K] [Fintype σ] {α β : Type}
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I)
    (input output : K) (initial : σ) (ea : α → List A) (eb : β → List A) (f : α → β)
    (steps size : Polynomial ℕ)
    (h : ∀ a, ∃ n ≤ steps.eval (ea a).length,
      Executes R (size.eval (ea a).length) p
        (ioStore input initial (ea a)) (ioStore output initial (eb (f a))) n) :
    Polytime ea eb f := by
  obtain ⟨r, overhead, hc⟩ := compile R library p
  classical
  have hout : ∀ a, Nonempty (TM2OutputsInTime
      (RoutineMachine.machine r input output initial) (ea a) (some (eb (f a)))
      ((steps * overhead.comp size).eval (ea a).length)) := by
    intro a
    obtain ⟨n, hn, he⟩ := h a
    obtain ⟨m, hm, hr⟩ := hc _ _ _ _ he
    obtain ⟨htm⟩ := RoutineMachine.outputs r input output initial (ea a) (eb (f a)) m hr
    have hb : m ≤ (steps * overhead.comp size).eval (ea a).length := by
      simpa only [eval_mul, eval_comp] using
        hm.trans (Nat.mul_le_mul_right (overhead.eval (size.eval (ea a).length)) hn)
    exact ⟨{ htm with steps_le_m := htm.steps_le_m.trans hb }⟩
  refine ⟨{
    tm := RoutineMachine.machine r input output initial
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := steps * overhead.comp size
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime (RoutineMachine.machine r input output initial)
    ((ea a).map id) (some ((eb (f a)).map id)) ((steps * overhead.comp size).eval (ea a).length)
  have transport (u v : List A) (hu : u = ea a) (hv : v = eb (f a)) :
      TM2OutputsInTime (RoutineMachine.machine r input output initial)
        u (some v) ((steps * overhead.comp size).eval (ea a).length) := by
    subst u
    subst v
    exact Classical.choice (hout a)
  exact transport ((ea a).map (id : A → A)) ((eb (f a)).map (id : A → A))
    (List.map_id _) (List.map_id _)

end Lax218471Proofs.Substitution

end

-- Original module Lax218471Proofs.OutputBounds
section

/-
The single-transition push-count argument is adapted from
Lax759944Proofs.TMToRam.Safety (registered source 134e398cef46599371df99f10c9007bc34ba3868).
Here it is used directly for ordinary finite TM2 runs, without a RAM compiler.
-/

namespace Lax218471Proofs.OutputBounds

open Turing Lax218471.PolynomialTime Polynomial

/-- Maximum number of pushes to one selected stack along an execution path
inside one atomic statement. -/
def pushBudget (tm : FinTM2) (target : tm.K) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push k _ q =>
      (if target = k then 1 else 0) + pushBudget tm target q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBudget tm target q
  | .branch _ yes no =>
      max (pushBudget tm target yes) (pushBudget tm target no)
  | .goto _ | .halt => 0

/-- Worst per-transition push count for a fixed stack of a fixed machine. -/
noncomputable def machinePushBudget (tm : FinTM2) (k : tm.K) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup fun l => pushBudget tm k (tm.m l)

theorem pushBudget_le_machinePushBudget (tm : FinTM2) (k : tm.K)
    (l : tm.Λ) :
    pushBudget tm k (tm.m l) ≤ machinePushBudget tm k := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBudget tm k (tm.m l))
    (Finset.mem_univ l)

/-- One atomic statement grows a stack by at most its syntactic push budget. -/
theorem stepAux_stack_length_le (tm : FinTM2)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (s : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (target : tm.K) :
    ((TM2.stepAux q s S).stk target).length ≤
      (S target).length + pushBudget tm target q := by
  let _ : DecidableEq tm.K := tm.kDecidableEq
  induction q generalizing s S with
  | push k f q ih =>
      specialize ih s (Function.update S k (f s :: S k))
      by_cases h : target = k
      · subst target
        rw [Function.update_self] at ih
        simpa [pushBudget, Nat.add_assoc] using ih
      · rw [Function.update_of_ne h] at ih
        simpa [pushBudget, h] using ih
  | peek k f q ih => simpa [pushBudget] using ih (f s (S k).head?) S
  | pop k f q ih =>
      have htail := ih (f s (S k).head?) (Function.update S k (S k).tail)
      simp only [TM2.stepAux]
      by_cases h : target = k
      · subst target
        rw [Function.update_self] at htail
        have hlen : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
        simp only [pushBudget]
        omega
      · rw [Function.update_of_ne h] at htail
        simpa [pushBudget] using htail
  | load f q ih => simpa [pushBudget] using ih (f s) S
  | branch f yes no ihy ihn =>
      cases hf : f s
      · have h := ihn s S
        simp [TM2.stepAux, hf, pushBudget]
        exact h.trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
      · have h := ihy s S
        simp [TM2.stepAux, hf, pushBudget]
        exact h.trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, pushBudget]
  | halt => simp [TM2.stepAux, pushBudget]

theorem run_length (tm : FinTM2) {a b : tm.Cfg} {n : ℕ}
    (h : Runs tm.step a b n) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + n * machinePushBudget tm k := by
  induction h with
  | refl => simp
  | @cons a b c n hab hbc ih =>
      cases a with
      | mk l v stk =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hab
          | some l =>
              have hb : TM2.stepAux (tm.m l) v stk = b := Option.some.inj hab
              have hs := stepAux_stack_length_le tm (tm.m l) v stk k
              have hp := pushBudget_le_machinePushBudget tm k l
              rw [hb] at hs
              simp only [Nat.add_mul, Nat.one_mul]
              omega

theorem output_length (tm : FinTM2) (xs : List (tm.Γ tm.k₀))
    (ys : List (tm.Γ tm.k₁)) (bound : ℕ)
    (h : TM2OutputsInTime tm xs (some ys) bound) :
    ys.length ≤ xs.length + bound * machinePushBudget tm tm.k₁ := by
  have hr := run_length tm (Runs.of_iterate h.evals_in_steps) tm.k₁
  have hi (k : tm.K) : ((initList tm xs).stk k).length ≤ xs.length := by
    simp only [initList]
    split
    · rename_i he; subst k; rfl
    · simp
  have hm := Nat.mul_le_mul_right (machinePushBudget tm tm.k₁) h.steps_le_m
  have hh := hr.trans (Nat.add_le_add (hi tm.k₁) hm)
  simpa [haltList] using hh

theorem polytime_size {α β A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : Polytime ea eb f) : ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length := by
  obtain ⟨m⟩ := h
  refine ⟨X + m.time * C (machinePushBudget m.tm m.tm.k₁), ?_⟩
  intro a
  have hh := output_length m.tm _ _ _ (m.outputsFun a)
  simpa using hh

def implementation {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) : Implementation (Graph ea eb f) where
  toTM2ComputableAux := m.toTM2ComputableAux
  time := m.time
  correct := by
    intro x y h
    obtain ⟨a, rfl, rfl⟩ := h
    exact ⟨m.outputsFun a⟩

theorem graph_realizable {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (h : Polytime ea eb f) : Nonempty (Implementation (Graph ea eb f)) := by
  obtain ⟨m⟩ := h
  exact ⟨implementation m⟩

end Lax218471Proofs.OutputBounds

end

-- Original module Lax218471Proofs.Combinators
section

namespace Lax218471Proofs.Combinators

open Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Polynomial

/--
---
conclusion: Lax218471.Combinators.output_size
---
-/
theorem output_size {α β A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : Polytime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length :=
  OutputBounds.polytime_size h

/--
---
conclusion: Lax218471.Combinators.graph_realizable
---
-/
theorem graph_realizable {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (h : Polytime ea eb f) : Nonempty (Implementation (Graph ea eb f)) :=
  OutputBounds.graph_realizable h

theorem store_replace {A σ : Type} (initial : σ) (xs ys : List A) :
    (⟨(ioStore () initial xs).state,
      Function.update (ioStore () initial xs).stk () ys⟩ : Store (fun _ : Unit => A) σ) =
      ioStore () initial ys := by
  simp [ioStore]

/--
---
conclusion: Lax218471.Combinators.comp
---
-/
theorem comp {α β γ A : Type} [Fintype A] [Inhabited A]
    {ea : α → List A} {eb : β → List A} {ec : γ → List A}
    {f : α → β} {g : β → γ} (hf : Polytime ea eb f) (hg : Polytime eb ec g) :
    Polytime ea ec (g ∘ f) := by
  classical
  obtain ⟨sf, hsf⟩ := output_size hf
  obtain ⟨sg, hsg⟩ := output_size hg
  let R : Bool → List A → List A → Prop := fun b =>
    if b then Graph eb ec g else Graph ea eb f
  have library : ∀ b, Nonempty (Implementation (R b)) := by
    intro b; cases b
    · exact graph_realizable hf
    · exact graph_realizable hg
  let p : Program Unit A Unit Bool := .seq (.call false ()) (.call true ())
  apply Substitution.polytime R library p () () () ea ec (g ∘ f) (C 2) (X + sf + sg.comp sf)
  intro a
  have hmid := hsf a
  have hout := (hsg (f a)).trans (PolynomialBounds.eval_mono sg hmid)
  have hinput : (ea a).length ≤ (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have hmiddle : (eb (f a)).length ≤ (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have houtput : (ec (g (f a))).length ≤ (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have hfirst := Executes.call (R := R) (σ := Unit) false () (ioStore () () (ea a)) (eb (f a))
    (by exact ⟨a, by simp [ioStore], rfl⟩) (by simpa [ioStore] using hinput) hmiddle
  rw [store_replace] at hfirst
  have hsecond := Executes.call (R := R) (σ := Unit) true () (ioStore () () (eb (f a))) (ec (g (f a)))
    (by exact ⟨f a, by simp [ioStore], rfl⟩) (by simpa [ioStore] using hmiddle) houtput
  rw [store_replace] at hsecond
  exact ⟨2, by simp, Executes.seq hfirst hsecond⟩

end Lax218471Proofs.Combinators

end

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1.H3 := by
  intro β eb h f hh hf
  exact Lax218471Proofs.Combinators.comp
    (ea := (id : List Bool → List Bool)) (eb := (id : List Bool → List Bool))
    (ec := eb) (f := h) (g := f) hh hf
