import Init
local notation "ℕ" => Nat
namespace Nat
def bits : Nat → List Bool
  | 0 => []
  | n+1 => decide ((n+1)%2=1) :: bits ((n+1)/2)
termination_by n => n
decreasing_by omega
end Nat
namespace OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
def encNat (n : Nat) : List Bool := (Nat.bits n).flatMap (fun b => [true,b]) ++ [false,false]
end OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-!
# A linear-time prefix parser for the canonical clause encoding

The format and the registered goal are due to @chenran818 (reduction #181759);
the initial encoding is due to @Dugongue. The leading unary count supplies a
stack budget. After the two self-delimiting headers, one token authorizes one
clause of three signed, self-delimiting numbers. Every input, including a
malformed word, traverses the finite transition table once.
-/

namespace ClausePrefix

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

inductive Field
  | headerN | headerT | first | second | third
  deriving DecidableEq

inductive Phase
  | unary | startClause | signSecond | signThird | discard
  | numStart (f : Field) | numBit (f : Field) | numEnd (f : Field)
  deriving DecidableEq

inductive CounterOp
  | same | add | sub

structure Action where
  next : Phase
  emit : Bool
  count : CounterOp

def afterField : Field → Phase
  | .headerN => .numStart .headerT
  | .headerT => .startClause
  | .first => .signSecond
  | .second => .signThird
  | .third => .startClause

def present : ℕ → Bool
  | 0 => false
  | _ + 1 => true

def nextCount : CounterOp → ℕ → ℕ
  | .same, k => k
  | .add, k => k+1
  | .sub, k => k-1

def transition : Phase → Bool → Bool → Action
  | .unary, _, true => ⟨.unary, false, .add⟩
  | .unary, _, false => ⟨.numStart .headerN, false, .same⟩
  | .startClause, true, _ => ⟨.numStart .first, true, .sub⟩
  | .startClause, false, _ => ⟨.discard, false, .same⟩
  | .signSecond, _, _ => ⟨.numStart .second, true, .same⟩
  | .signThird, _, _ => ⟨.numStart .third, true, .same⟩
  | .discard, _, _ => ⟨.discard, false, .same⟩
  | .numStart f, _, true => ⟨.numBit f, true, .same⟩
  | .numStart f, _, false => ⟨.numEnd f, true, .same⟩
  | .numBit f, _, _ => ⟨.numStart f, true, .same⟩
  | .numEnd f, _, _ => ⟨afterField f, true, .same⟩

def scan : Phase → ℕ → List Bool → List Bool
  | _, _, [] => []
  | ph, k, b :: xs =>
    let a := transition ph (present k) b
    let tail := scan a.next (nextCount a.count k) xs
    if a.emit then b :: tail else tail

def parse (xs : List Bool) : List Bool := scan .unary 0 xs

theorem discard_all (k : ℕ) (xs : List Bool) : scan .discard k xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa [scan, transition, nextCount] using ih

theorem no_budget (xs : List Bool) : scan .startClause 0 xs = [] := by
  cases xs with
  | nil => rfl
  | cons b xs => simp [scan, transition, present, nextCount, discard_all]

theorem read_budget (t k : ℕ) (xs : List Bool) :
    scan .unary k (List.replicate t true ++ false :: xs) =
      scan (.numStart .headerN) (k+t) xs := by
  induction t generalizing k with
  | zero => simp [scan, transition, nextCount]
  | succ t ih =>
    simpa [List.replicate_succ, scan, transition, nextCount, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using ih (k+1)

theorem read_number (f : Field) (k n : ℕ) (xs : List Bool) :
    scan (.numStart f) k (encNat n ++ xs) =
      encNat n ++ scan (afterField f) k xs := by
  have raw (bits : List Bool) :
      scan (.numStart f) k
          (bits.flatMap (fun b => [true, b]) ++ false :: false :: xs) =
        bits.flatMap (fun b => [true, b]) ++ false :: false :: scan (afterField f) k xs := by
    induction bits with
    | nil => simp [scan, transition, nextCount]
    | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, scan, transition, nextCount] using
        congrArg (fun ys => true :: b :: ys) ih
  simpa [encNat, List.append_assoc] using raw (Nat.bits n)

def clause (c : Fin 3 → ℕ × Bool) : List Bool :=
  (List.finRange 3).flatMap (fun i => (c i).2 :: encNat (c i).1)

theorem clause_expand (c : Fin 3 → ℕ × Bool) :
    clause c = (c 0).2 :: (encNat (c 0).1 ++
      (c 1).2 :: (encNat (c 1).1 ++ (c 2).2 :: encNat (c 2).1)) := by
  have idx : List.finRange 3 = [0,1,2] := by decide
  simp [clause, idx]

theorem read_clause (c : Fin 3 → ℕ × Bool) (k : ℕ) (xs : List Bool) :
    scan .startClause (k+1) (clause c ++ xs) =
      clause c ++ scan .startClause k xs := by
  simp [clause_expand, List.append_assoc, scan, transition, present, nextCount, read_number, afterField]

theorem read_clauses (t : ℕ) (cs : List (Fin 3 → ℕ × Bool)) (h : t ≤ cs.length) :
    scan .startClause t (cs.flatMap clause) = (cs.take t).flatMap clause := by
  induction t generalizing cs with
  | zero => simp [no_budget]
  | succ t ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simpa [List.flatMap_cons, read_clause] using congrArg (List.append (clause c)) (ih cs (by simpa using h))

theorem correct (n t : ℕ) (cs : List (Fin 3 → ℕ × Bool)) (h : t ≤ cs.length) :
    parse (List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ cs.flatMap clause) =
      encNat n ++ encNat t ++ (cs.take t).flatMap clause := by
  simp [parse, List.append_assoc, read_budget, read_number, afterField, read_clauses t cs h]

end ClausePrefix


namespace Function
variable {α : Sort u} {β : α → Sort v} [DecidableEq α]
def update (f : ∀ a, β a) (a' : α) (v : β a') (a : α) : β a :=
  if h : a = a' then Eq.ndrec v h.symm else f a

@[simp]
theorem update_self (a : α) (v : β a) (f : ∀ a, β a) : update f a v a = v :=
  dif_pos rfl

@[simp]
theorem update_of_ne {a a' : α} (h : a ≠ a') (v : β a') (f : ∀ a, β a) : update f a' v a = f a :=
  dif_neg h

end Function

def Nat.iterate {α : Sort u} (op : α → α) : ℕ → α → α
  | 0, a => a
  | succ k, a => iterate op k (op a)

notation:max f "^[" n "]" => Nat.iterate f n

namespace Function
variable {α : Type u} (f : α → α)
@[simp]
theorem iterate_zero : f^[0] = id :=
  rfl

theorem iterate_zero_apply (x : α) : f^[0] x = x :=
  rfl

@[simp]
theorem iterate_succ (n : ℕ) : f^[n.succ] = f^[n] ∘ f :=
  rfl

theorem iterate_succ_apply (n : ℕ) (x : α) : f^[n.succ] x = f^[n] (f x) :=
  rfl
end Function

namespace Turing
open Function
namespace TM2

variable {K : Type _}

-- Index type of tapeContents
variable (Γ : K → Type _)

-- Type of stack elements
variable (Λ : Type _)

-- Type of function labels
variable (σ : Type _)

-- Type of variable settings

inductive Stmt
  | push : ∀ k, (σ → Γ k) → Stmt → Stmt
  | peek : ∀ k, (σ → Option (Γ k) → σ) → Stmt → Stmt
  | pop : ∀ k, (σ → Option (Γ k) → σ) → Stmt → Stmt
  | load : (σ → σ) → Stmt → Stmt
  | branch : (σ → Bool) → Stmt → Stmt → Stmt
  | goto : (σ → Λ) → Stmt
  | halt : Stmt

open Stmt

instance Stmt.inhabited : Inhabited (Stmt Γ Λ σ) :=
  ⟨halt⟩


structure Cfg where
  
  l : Option Λ
  
  var : σ
  
  stk : ∀ k, List (Γ k)

instance Cfg.inhabited [Inhabited σ] : Inhabited (Cfg Γ Λ σ) :=
  ⟨⟨default, default, default⟩⟩

variable {Γ Λ σ}

section
variable [DecidableEq K]


def stepAux : Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → Cfg Γ Λ σ
  | push k f q, v, S => stepAux q v (update S k (f v :: S k))
  | peek k f q, v, S => stepAux q (f v (S k).head?) S
  | pop k f q, v, S => stepAux q (f v (S k).head?) (update S k (S k).tail)
  | load a q, v, S => stepAux q (a v) S
  | branch f q₁ q₂, v, S => cond (f v) (stepAux q₁ v S) (stepAux q₂ v S)
  | goto f, v, S => ⟨some (f v), v, S⟩
  | halt, v, S => ⟨none, v, S⟩


def step (M : Λ → Stmt Γ Λ σ) : Cfg Γ Λ σ → Option (Cfg Γ Λ σ)
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ => some (stepAux (M l) v S)

end
end TM2

structure FinTM2 where
  
  {K : Type} [kDecidableEq : DecidableEq K]
  
  
  (k₀ k₁ : K)
  
  (Γ : K → Type)
  
  (Λ : Type)
  
  (main : Λ)
  
  
  (σ : Type)
  
  (initialState : σ)
  
  
  
  (m : Λ → Turing.TM2.Stmt Γ Λ σ)


namespace FinTM2

section

variable (tm : FinTM2)

instance decidableEqK : DecidableEq tm.K :=
  tm.kDecidableEq

instance inhabitedσ : Inhabited tm.σ :=
  ⟨tm.initialState⟩


def Stmt : Type :=
  Turing.TM2.Stmt tm.Γ tm.Λ tm.σ

instance inhabitedStmt : Inhabited (Stmt tm) :=
  inferInstanceAs (Inhabited (Turing.TM2.Stmt tm.Γ tm.Λ tm.σ))


def Cfg : Type :=
  Turing.TM2.Cfg tm.Γ tm.Λ tm.σ

instance inhabitedCfg : Inhabited (Cfg tm) :=
  Turing.TM2.Cfg.inhabited _ _ _


@[simp]
def step : tm.Cfg → Option tm.Cfg :=
  Turing.TM2.step tm.m

end

end FinTM2


def initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) : tm.Cfg where
  l := Option.some tm.main
  var := tm.initialState
  stk k :=
    @dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀) (fun h => by rw [h]; exact s)
      fun _ => []


def haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) : tm.Cfg where
  l := Option.none
  var := tm.initialState
  stk k :=
    @dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁) (fun h => by rw [h]; exact s)
      fun _ => []
end Turing

namespace ClausePrefix

open Turing

inductive Tape
  | input | output | budget
  deriving DecidableEq

inductive Label
  | reading (ph : Phase) | clearing | reversing
  deriving DecidableEq

abbrev Instruction := TM2.Stmt (fun _ : Tape => Bool) Label (Option Bool)

def jump (label : Label) : Instruction := .load (fun _ => none) (.goto (fun _ => label))

def perform (a : Action) (b : Bool) : Instruction :=
  let finish := jump (.reading a.next)
  let write := if a.emit then .push .output (fun _ => b) finish else finish
  match a.count with
  | .same => write
  | .add => .push .budget (fun _ => true) write
  | .sub => .pop .budget (fun _ _ => none) write

def inspectBudget (ph : Phase) (b : Bool) : Instruction :=
  .peek .budget (fun _ val => val)
    (.branch Option.isSome (perform (transition ph true b) b) (perform (transition ph false b) b))

def code : Label → Instruction
  | .reading ph =>
    .pop .input (fun _ val => val)
      (.branch Option.isSome
        (.branch (fun s => s.getD false) (inspectBudget ph true) (inspectBudget ph false))
        (jump .clearing))
  | .clearing =>
    .pop .budget (fun _ val => val)
      (.branch Option.isSome (jump .clearing) (jump .reversing))
  | .reversing =>
    .pop .output (fun _ val => val)
      (.branch Option.isSome
        (.push .input (fun s => s.getD false) (jump .reversing))
        (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .input
  Γ := fun _ => Bool
  Λ := Label
  main := .reading .unary
  σ := Option Bool
  initialState := none
  m := code

def tapeContents (xs ys zs : List Bool) : Tape → List Bool
  | .input => xs
  | .output => ys
  | .budget => zs

@[simp] theorem stacks_in (xs ys zs : List Bool) : tapeContents xs ys zs .input = xs := rfl
@[simp] theorem stacks_out (xs ys zs : List Bool) : tapeContents xs ys zs .output = ys := rfl
@[simp] theorem stacks_budget (xs ys zs : List Bool) : tapeContents xs ys zs .budget = zs := rfl

@[simp] theorem update_input (xs ys zs v : List Bool) :
    Function.update (tapeContents xs ys zs) .input v = tapeContents v ys zs := by
  funext i; cases i <;> simp [tapeContents, Function.update]

@[simp] theorem update_output (xs ys zs v : List Bool) :
    Function.update (tapeContents xs ys zs) .output v = tapeContents xs v zs := by
  funext i; cases i <;> simp [tapeContents, Function.update]

@[simp] theorem update_budget (xs ys zs v : List Bool) :
    Function.update (tapeContents xs ys zs) .budget v = tapeContents xs ys v := by
  funext i; cases i <;> simp [tapeContents, Function.update]

def cfg (label : Option Label) (xs ys : List Bool) (k : ℕ) : machine.Cfg :=
  ⟨label, none, tapeContents xs ys (List.replicate k true)⟩

def remember (emit b : Bool) (ys : List Bool) := if emit then b :: ys else ys

private theorem eq_cfg (a b : machine.Cfg) (l : a.l = b.l) (v : a.var = b.var)
    (w : a.stk = b.stk) : a = b := by
  cases a with | mk al av aw =>
    cases b with | mk bl bv bw =>
      cases l
      cases v
      cases w
      rfl

theorem perform_step (a : Action) (b : Bool) (s : Option Bool)
    (xs ys : List Bool) (k : ℕ) :
    TM2.stepAux (perform a b) s (tapeContents xs ys (List.replicate k true)) =
      cfg (some (.reading a.next)) xs (remember a.emit b ys) (nextCount a.count k) := by
  rcases a with ⟨ph,e,op⟩
  cases e <;> cases op <;> cases k <;>
    simp [perform, jump, TM2.stepAux, cfg, remember, nextCount, List.replicate_succ] <;> rfl

theorem inspect_step (ph : Phase) (b : Bool) (s : Option Bool) (xs ys : List Bool) (k : ℕ) :
    let a := transition ph (present k) b
    TM2.stepAux (inspectBudget ph b) s (tapeContents xs ys (List.replicate k true)) =
      cfg (some (.reading a.next)) xs (remember a.emit b ys) (nextCount a.count k) := by
  cases k with
  | zero => exact perform_step (transition ph false b) b none xs ys 0
  | succ k => exact perform_step (transition ph true b) b (some true) xs ys (k+1)

theorem reading_step (ph : Phase) (k : ℕ) (b : Bool) (xs ys : List Bool) :
    let a := transition ph (present k) b
    machine.step (cfg (some (.reading ph)) (b::xs) ys k) =
      some (cfg (some (.reading a.next)) xs (remember a.emit b ys) (nextCount a.count k)) := by
  cases b with
  | false =>
      change some (TM2.stepAux (inspectBudget ph false) (some false)
        (Function.update (tapeContents (false::xs) ys (List.replicate k true)) .input xs)) = _
      rw [update_input]
      exact congrArg some (inspect_step ph false (some false) xs ys k)
  | true =>
      change some (TM2.stepAux (inspectBudget ph true) (some true)
        (Function.update (tapeContents (true::xs) ys (List.replicate k true)) .input xs)) = _
      rw [update_input]
      exact congrArg some (inspect_step ph true (some true) xs ys k)

theorem end_reading (ph : Phase) (ys : List Bool) (k : ℕ) :
    machine.step (cfg (some (.reading ph)) [] ys k) = some (cfg (some .clearing) [] ys k) := by
  apply congrArg some
  apply eq_cfg
  · rfl
  · rfl
  · funext i; cases i <;> rfl

theorem clear_succ (ys : List Bool) (k : ℕ) :
    machine.step (cfg (some .clearing) [] ys (k+1)) = some (cfg (some .clearing) [] ys k) := by
  apply congrArg some
  apply eq_cfg
  · rfl
  · rfl
  · funext i; cases i <;> rfl

theorem clear_zero (ys : List Bool) :
    machine.step (cfg (some .clearing) [] ys 0) = some (cfg (some .reversing) [] ys 0) := by
  apply congrArg some
  apply eq_cfg
  · rfl
  · rfl
  · funext i; cases i <;> rfl

theorem reverse_cons (b : Bool) (xs ys : List Bool) :
    machine.step (cfg (some .reversing) xs (b::ys) 0) =
      some (cfg (some .reversing) (b::xs) ys 0) := by
  apply congrArg some
  apply eq_cfg
  · rfl
  · rfl
  · funext i; cases i <;> rfl

theorem reverse_empty (xs : List Bool) :
    machine.step (cfg (some .reversing) xs [] 0) = some (cfg none xs [] 0) := by
  apply congrArg some
  apply eq_cfg
  · rfl
  · rfl
  · funext i; cases i <;> rfl

def run (a b : machine.Cfg) (m : ℕ) : Prop :=
  (fun s : Option machine.Cfg => s.bind machine.step)^[m] (some a) = some b

theorem first_step {a b c : machine.Cfg} {m : ℕ} (step : machine.step a = some b)
    (rest : run b c m) : run a c (m+1) := by
  unfold run
  rw [Function.iterate_succ_apply]
  change (fun s : Option machine.Cfg => s.bind machine.step)^[m] (machine.step a) = some c
  rw [step]
  exact rest

theorem reverse_run (xs ys : List Bool) :
    run (cfg (some .reversing) xs ys 0) (cfg none (ys.reverse ++ xs) [] 0) (ys.length+1) := by
  induction ys generalizing xs with
  | nil => exact first_step (reverse_empty xs) (by rfl)
  | cons b ys ih =>
    simpa [List.reverse_cons, List.append_assoc] using first_step (reverse_cons b xs ys) (ih (b::xs))

theorem clear_run (ys : List Bool) (k : ℕ) :
    run (cfg (some .clearing) [] ys k) (cfg none ys.reverse [] 0) (ys.length+2+k) := by
  induction k with
  | zero =>
    simpa using first_step (clear_zero ys) (reverse_run [] ys)
  | succ k ih =>
    exact first_step (clear_succ ys k) ih

theorem budget_growth (op : CounterOp) (k : ℕ) : nextCount op k ≤ k+1 := by
  cases op with
  | same => change k ≤ k+1; omega
  | add => exact Nat.le_refl _
  | sub => change k-1 ≤ k+1; omega

theorem remember_growth (emit b : Bool) (ys : List Bool) :
    (remember emit b ys).length ≤ ys.length+1 := by
  cases emit <;> simp [remember]

theorem reading_run (ph : Phase) (xs ys : List Bool) (k : ℕ) :
    ∃ m ≤ 3*xs.length + k + ys.length + 3,
      run (cfg (some (.reading ph)) xs ys k) (cfg none (ys.reverse ++ scan ph k xs) [] 0) m := by
  induction xs generalizing ph k ys with
  | nil =>
    refine ⟨ys.length+2+k+1, by simp; omega, ?_⟩
    simpa [scan] using first_step (end_reading ph ys k) (clear_run ys k)
  | cons b xs ih =>
    let a := transition ph (present k) b
    obtain ⟨m, hm, hr⟩ := ih (ph := a.next)
      (ys := remember a.emit b ys) (k := nextCount a.count k)
    refine ⟨m+1, ?_, ?_⟩
    · have hk := budget_growth a.count k
      have hy := remember_growth a.emit b ys
      simp only [List.length_cons]
      omega
    · have step := first_step (reading_step ph k b xs ys) hr
      have move (emit : Bool) (tail : List Bool) :
          (remember emit b ys).reverse ++ tail =
            ys.reverse ++ (if emit then b :: tail else tail) := by
        cases emit <;> simp [remember, List.reverse_cons, List.append_assoc]
      have outs : (remember a.emit b ys).reverse ++ scan a.next (nextCount a.count k) xs =
          ys.reverse ++ scan ph k (b::xs) :=
        move a.emit _
      rw [← outs]
      exact step

theorem init_as_cfg (xs : List Bool) :
    initList machine xs = cfg (some (.reading .unary)) xs [] 0 := by
  refine eq_cfg (a := initList machine xs)
    (b := cfg (some (.reading .unary)) xs [] 0) rfl rfl ?_
  funext i
  cases i <;> rfl

theorem halt_as_cfg (xs : List Bool) : haltList machine xs = cfg none xs [] 0 := by
  refine eq_cfg (a := haltList machine xs) (b := cfg none xs [] 0) rfl rfl ?_
  funext i
  cases i <;> rfl


end ClausePrefix

structure Polynomial (R : Type) where
  eval : R → R
structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
def Equiv.refl (α : Type) : Equiv α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
namespace StateTransition
structure EvalsTo {σ : Type u} (f : σ → Option σ) (a : σ) (b : Option σ) where
  
  steps : ℕ
  evals_in_steps : (flip bind f)^[steps] a = b





structure EvalsToInTime {σ : Type u} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) extends
  EvalsTo f a b where
  steps_le_m : steps ≤ m


end StateTransition
namespace Turing
open StateTransition
def TM2OutputsInTime (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : Option (List (tm.Γ tm.k₁)))
    (m : ℕ) :=
  EvalsToInTime tm.step (initList tm l) ((Option.map (haltList tm)) l') m

structure TM2ComputableAux (Γ₀ Γ₁ : Type) where
  /-- the underlying bundled TM2 -/
  tm : FinTM2
  /-- the input alphabet is equivalent to `Γ₀` -/
  inputAlphabet : Equiv (tm.Γ tm.k₀) Γ₀
  /-- the output alphabet is equivalent to `Γ₁` -/
  outputAlphabet : Equiv (tm.Γ tm.k₁) Γ₁

structure TM2ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
  (f : α → β) extends TM2ComputableAux αΓ βΓ where
  /-- a polynomial time function -/
  time : Polynomial ℕ
  /-- proof that this machine outputs `f` in at most `time(input.length)` steps -/
  outputsFun :
    ∀ a,
      TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea a))
        (Option.some ((List.map outputAlphabet.invFun) (eb (f a))))
        (time.eval (ea a).length)


end Turing

namespace Polynomial
instance : OfNat (Polynomial Nat) n := ⟨⟨fun _ => n⟩⟩
instance : Add (Polynomial Nat) := ⟨fun f g => ⟨fun x => f.eval x + g.eval x⟩⟩
instance : Mul (Polynomial Nat) := ⟨fun f g => ⟨fun x => f.eval x * g.eval x⟩⟩
def X : Polynomial Nat := ⟨id⟩
@[simp] theorem eval_add (x : Nat) (f g : Polynomial Nat) :
    (f+g).eval x = f.eval x + g.eval x := rfl
@[simp] theorem eval_mul (x : Nat) (f g : Polynomial Nat) :
    (f*g).eval x = f.eval x * g.eval x := rfl
@[simp] theorem eval_X (x : Nat) : X.eval x = x := rfl
@[simp] theorem eval_three (x : Nat) : (3 : Polynomial Nat).eval x = 3 := rfl
end Polynomial

namespace ClausePrefix
open Turing Polynomial
theorem polytime : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id parse) := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 3*X+3
    outputsFun := ?_ }⟩
  intro xs
  let execution := reading_run .unary xs [] 0
  let m := execution.choose
  have hm : m ≤ 3*xs.length + 0 + ([] : List Bool).length + 3 := execution.choose_spec.1
  have hr : run (cfg (some (.reading .unary)) xs [] 0)
      (cfg none (([] : List Bool).reverse ++ scan .unary 0 xs) [] 0) m := execution.choose_spec.2
  change TM2OutputsInTime machine (xs.map id) (some ((parse xs).map id))
    ((3*X+3 : Polynomial ℕ).eval xs.length)
  have transport (u v : List Bool) (hu : u = xs) (hv : v = parse xs) :
      TM2OutputsInTime machine u (some v) ((3*X+3 : Polynomial ℕ).eval xs.length) := by
    subst u
    subst v
    refine ⟨⟨m, ?_⟩, ?_⟩
    · change (fun c : Option machine.Cfg => c.bind machine.step)^[m]
        (some (initList machine xs)) = some (haltList machine (parse xs))
      rw [init_as_cfg, halt_as_cfg]
      simpa [parse, run] using hr
    · simpa using hm
  exact transport (xs.map (id : Bool → Bool)) ((parse xs).map (id : Bool → Bool))
    (List.map_id _) (List.map_id _)

end ClausePrefix
#print axioms ClausePrefix.polytime

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
def H2 : Prop :=
  ∃ h : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id h) ∧
    ∀ (n t : ℕ) (cs : List (Fin 3 → ℕ × Bool)), t ≤ cs.length →
      let e := fun c : Fin 3 → ℕ × Bool =>
        (List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)
      h (List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ cs.flatMap e) =
        encNat n ++ encNat t ++ (cs.take t).flatMap e

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1.H2 := by
  exact ⟨ClausePrefix.parse, ClausePrefix.polytime, ClausePrefix.correct⟩

#print axioms OMA.solution
