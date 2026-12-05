import Init
local notation "ℕ" => Nat
namespace List
theorem replicate_add (m n) (a : α) : replicate (m + n) a = replicate m a ++ replicate n a := by
  rw [replicate_append_replicate]
end List


namespace DensityHeader

inductive Tape
  | input | digitsRev | nRev | digits | bodyRev | fuel | zeros | unary | toHalf | half | tRev | out
  deriving DecidableEq

inductive Phase
  | first | firstData | firstEnd | second | secondData | secondEnd | body | readyDigits
  | tick | borrow | restore | halvingStart | pairEven | pairOdd | restoreHalf | bodyOut
  | tOut | nOut | budgetOut | clear
  deriving DecidableEq

structure Stacks where
  input : List Bool := []
  digitsRev : List Bool := []
  nRev : List Bool := []
  digits : List Bool := []
  bodyRev : List Bool := []
  fuel : List Bool := []
  zeros : List Bool := []
  unary : List Bool := []
  toHalf : List Bool := []
  half : List Bool := []
  tRev : List Bool := []
  out : List Bool := []

def Stacks.get (s : Stacks) : Tape → List Bool
  | .input => s.input
  | .digitsRev => s.digitsRev
  | .nRev => s.nRev
  | .digits => s.digits
  | .bodyRev => s.bodyRev
  | .fuel => s.fuel
  | .zeros => s.zeros
  | .unary => s.unary
  | .toHalf => s.toHalf
  | .half => s.half
  | .tRev => s.tRev
  | .out => s.out

def Stacks.set (s : Stacks) (k : Tape) (v : List Bool) : Stacks :=
  match k with
  | .input => {s with input := v}
  | .digitsRev => {s with digitsRev := v}
  | .nRev => {s with nRev := v}
  | .digits => {s with digits := v}
  | .bodyRev => {s with bodyRev := v}
  | .fuel => {s with fuel := v}
  | .zeros => {s with zeros := v}
  | .unary => {s with unary := v}
  | .toHalf => {s with toHalf := v}
  | .half => {s with half := v}
  | .tRev => {s with tRev := v}
  | .out => {s with out := v}

/-- Microinstructions inspect one tape head or perform one static Boolean tape edit.
Each syntax tree compiles into one (possibly branching) TM2 instruction. -/
inductive Micro (Λ : Type)
  | inspect : Tape → Micro Λ → Micro Λ → Micro Λ → Micro Λ
  | drop : Tape → Micro Λ → Micro Λ
  | push : Tape → Bool → Micro Λ → Micro Λ
  | jump : Λ → Micro Λ
  | halt : Micro Λ

def Micro.eval {Λ : Type} : Micro Λ → Stacks → Option Λ × Stacks
  | .inspect k empty zero one, s =>
    match s.get k with
    | [] => empty.eval s
    | false :: _ => zero.eval s
    | true :: _ => one.eval s
  | .drop k rest, s => rest.eval (s.set k (s.get k).tail)
  | .push k b rest, s => rest.eval (s.set k (b :: s.get k))
  | .jump l, s => (some l,s)
  | .halt, s => (none,s)

def Micro.marks {Λ : Type} (k : Tape) (n : ℕ) (c : Micro Λ) : Micro Λ :=
  Nat.rec c (fun _ t => .push k true t) n

theorem Micro.marks_eval {Λ : Type} (k : Tape) (n : ℕ) (c : Micro Λ) (s : Stacks) :
    (Micro.marks k n c).eval s = c.eval (s.set k (List.replicate n true ++ s.get k)) := by
  induction n generalizing s with
  | zero => cases k <;> rfl
  | succ n ih =>
    change (marks k n c).eval (s.set k (true :: s.get k)) = _
    rw [ih]
    have rep (xs : List Bool) : List.replicate n true ++ true :: xs =
        List.replicate (n+1) true ++ xs := by
      simp [List.replicate_add, List.append_assoc]
    cases k <;> simp only [Stacks.get, Stacks.set, rep]

def Micro.move {Λ : Type} (a b : Tape) (c empty : Micro Λ) : Micro Λ :=
  .inspect a empty (.drop a (.push b false c)) (.drop a (.push b true c))

def Micro.flush {Λ : Type} (a : Tape) (c empty : Micro Λ) : Micro Λ :=
  .inspect a empty (.drop a c) (.drop a c)

def Micro.clear (ks : List Tape) (changed : Bool) (l : Λ) : Micro Λ :=
  match ks with
  | [] => if changed then .jump l else .halt
  | k :: ts => .inspect k (Micro.clear ts changed l)
      (.drop k (Micro.clear ts true l)) (.drop k (Micro.clear ts true l))

def clearTapes : List Tape :=
  [.fuel,.zeros,.digits]

def program (p : ℕ) {q : ℕ} (hq : 0 < q) (ph : Phase) (r : Fin q) : Micro (Phase × Fin q) :=
  let j := fun x : Phase => Micro.jump (x,r)
  match ph with
  | .first => .inspect .input (j .second) (.drop .input (j .firstEnd)) (.drop .input (j .firstData))
  | .second => .inspect .input (j .body) (.drop .input (j .secondEnd)) (.drop .input (j .secondData))
  | .firstData =>
    let save := fun b => Micro.drop .input (.push .digitsRev b (.push .nRev b (j .first)))
    .inspect .input (j .first) (save false) (save true)
  | .secondData => .drop .input (j .second)
  | .firstEnd => .drop .input (j .second)
  | .secondEnd => .drop .input (j .body)
  | .body =>
    let save := fun b => Micro.drop .input (.push .bodyRev b (.push .fuel true (j .body)))
    .inspect .input (j .readyDigits) (save false) (save true)
  | .readyDigits => .move .digitsRev .digits (j .readyDigits) (j .tick)
  | .tick => .flush .fuel (j .borrow) (j .halvingStart)
  | .borrow => .inspect .digits (j .halvingStart)
      (.drop .digits (.push .zeros true (j .borrow))) (.drop .digits (.push .digits false (j .restore)))
  | .restore =>
    let c := (r.val + p) / q
    let t := Micro.jump (.tick, (⟨(r.val+p)%q, Nat.mod_lt _ hq⟩ : Fin q))
    let add := Micro.marks .unary c (.marks .toHalf c t)
    .inspect .zeros add (.drop .zeros (.push .digits true (j .restore)))
      (.drop .zeros (.push .digits true (j .restore)))
  | .halvingStart => .inspect .toHalf (j .bodyOut) (j .pairEven) (j .pairEven)
  | .pairEven => .flush .toHalf (j .pairOdd) (.push .tRev false (j .restoreHalf))
  | .pairOdd => .flush .toHalf (.push .half true (j .pairEven)) (.push .tRev true (j .restoreHalf))
  | .restoreHalf => .flush .half (.push .toHalf true (j .restoreHalf)) (j .halvingStart)
  | .bodyOut => .move .bodyRev .out (j .bodyOut) (.push .out false (.push .out false (j .tOut)))
  | .tOut | .nOut =>
    let (k,onEmpty) := if ph = .tOut then (Tape.tRev, .push .out false (.push .out false (j .nOut)))
      else (Tape.nRev, .push .out false (j .budgetOut))
    let put := fun b => Micro.drop k (.push .out b (.push .out true (j ph)))
    .inspect k onEmpty (put false) (put true)
  | .budgetOut => .flush .unary (.push .out true (j .budgetOut)) (j .clear)
  | .clear => Micro.clear clearTapes false (.clear,r)

def step (p : ℕ) {q : ℕ} (hq : 0 < q) (v : Phase × Fin q × Stacks) :
    Option Phase × Fin q × Stacks :=
  match (program p hq v.1 v.2.1).eval v.2.2 with
  | (none,s) => (none,v.2.1,s)
  | (some (ph,r),s) => (some ph,r,s)

inductive Runs (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ℕ → Phase → Fin q → Stacks → Option Phase → Fin q → Stacks → Prop
  | zero {ph r s} : Runs p hq 0 ph r s (some ph) r s
  | next {ph r s mid rm sm n goal rg sg} :
    step p hq (ph,r,s) = (some mid,rm,sm) →
    Runs p hq n mid rm sm goal rg sg → Runs p hq (n+1) ph r s goal rg sg
  | halt {ph r s rg sg} : step p hq (ph,r,s) = (none,rg,sg) →
    Runs p hq 1 ph r s none rg sg

private theorem Runs.continue {p q : ℕ} {hq : 0 < q} {n ph r s dest rm sm}
    (first : Runs p hq n ph r s dest rm sm) :
    match dest with
    | none => True
    | some mid => ∀ {m goal rg sg}, Runs p hq m mid rm sm goal rg sg →
        Runs p hq (n+m) ph r s goal rg sg := by
  induction first with
  | zero => exact fun last => by simpa using last
  | @next ph r s mid rm sm n dest rg sg hs rest ih =>
    cases dest with
    | none => trivial
    | some d => exact fun last => by simpa only [Nat.succ_add] using Runs.next hs (ih last)
  | halt => trivial

theorem Runs.append {p q : ℕ} {hq : 0 < q} {n m ph r s mid rm sm goal rg sg}
    (first : Runs p hq n ph r s (some mid) rm sm) (last : Runs p hq m mid rm sm goal rg sg) :
    Runs p hq (n+m) ph r s goal rg sg := first.continue last

end DensityHeader

theorem le_rfl {n : Nat} : n ≤ n := Nat.le_refl n
namespace Nat
@[elab_as_elim] theorem strong_induction_on {p : Nat → Prop} (n : Nat)
    (h : ∀ n, (∀ m, m < n → p m) → p n) : p n := Nat.strongRecOn n h
end Nat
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

-- Index type of stacks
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

namespace DensityHeader

open Turing

theorem Stacks.set_get (s : Stacks) (k : Tape) (xs : List Bool) :
    (s.set k xs).get = Function.update s.get k xs := by
  funext j
  cases k <;> cases j <;> simp [Stacks.get, Stacks.set, Function.update]

def Micro.compile {Λ : Type} : Micro Λ → TM2.Stmt (fun _ : Tape => Bool) Λ (Option Bool)
  | .inspect k empty zero one =>
    .peek k (fun _ h => h) (.branch Option.isSome
      (.branch (fun b => b.getD false) one.compile zero.compile) empty.compile)
  | .drop k c => .pop k (fun b _ => b) c.compile
  | .push k b c => .push k (fun _ => b) c.compile
  | .jump l => .load (fun _ => none) (.goto (fun _ => l))
  | .halt => .load (fun _ => none) .halt

theorem Micro.compile_correct {Λ : Type} (c : Micro Λ) (s : Stacks) (b : Option Bool) :
    TM2.stepAux c.compile b s.get = ⟨(c.eval s).1,none,(c.eval s).2.get⟩ := by
  induction c generalizing s b with
  | inspect k empty zero one ih₀ ih₁ ih₂ =>
    cases he : s.get k with
    | nil => simp [Micro.compile, Micro.eval, TM2.stepAux, he, ih₀]
    | cons a xs => cases a <;> simp [Micro.compile, Micro.eval, TM2.stepAux, he, ih₁, ih₂]
  | drop k c ih => simp [Micro.compile, Micro.eval, TM2.stepAux, ← Stacks.set_get, ih]
  | push k a c ih => simp [Micro.compile, Micro.eval, TM2.stepAux, ← Stacks.set_get, ih]
  | jump l => rfl
  | halt => rfl

def machine (p : ℕ) {q : ℕ} (hq : 0 < q) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Phase × Fin q
  main := (.first,⟨0,hq⟩)
  σ := Option Bool
  initialState := none
  m := fun l => (program p hq l.1 l.2).compile

def config (p : ℕ) {q : ℕ} (hq : 0 < q) (ph : Option Phase) (r : Fin q) (s : Stacks) :
    (machine p hq).Cfg := ⟨ph.map (fun l => (l,r)),none,s.get⟩

theorem compiled_step {p q : ℕ} {hq : 0<q} {ph : Phase} {r s dest rm sm}
    (h : step p hq (ph,r,s) = (dest,rm,sm)) :
    (machine p hq).step (config p hq (some ph) r s) = some (config p hq dest rm sm) := by
  change some (TM2.stepAux (program p hq ph r).compile none s.get) = _
  rw [Micro.compile_correct]
  cases he : (program p hq ph r).eval s with
  | mk a st =>
    cases a with
    | none => simp [step,he] at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl
    | some pair =>
      obtain ⟨d,v⟩ := pair
      simp [step,he] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl

def simulate (m : FinTM2) (n : ℕ) (a b : m.Cfg) : Prop :=
  (fun c : Option m.Cfg => c.bind m.step)^[n] (some a) = some b

private theorem simulate_succ {m : FinTM2} {n : ℕ} {a b c : m.Cfg}
    (ha : m.step a = some b) (hb : simulate m n b c) : simulate m (n+1) a c := by
  unfold simulate
  rw [Function.iterate_succ_apply]
  change (fun x : Option m.Cfg => x.bind m.step)^[n] (m.step a) = some c
  rw [ha]
  exact hb

theorem Runs.simulate {p q : ℕ} {hq : 0<q} {n ph r s dest rm sm}
    (run : Runs p hq n ph r s dest rm sm) : simulate (machine p hq) n
      (config p hq (some ph) r s) (config p hq dest rm sm) := by
  induction run with
  | zero => rfl
  | next hs _ ih => exact simulate_succ (compiled_step hs) ih
  | halt hs => exact simulate_succ (compiled_step hs) (by rfl)

private theorem config_ext {m : FinTM2} {a b : m.Cfg} (labels : a.l = b.l)
    (states : a.var = b.var) (tapes : a.stk = b.stk) : a=b := by
  cases a with | mk al av ast =>
    cases b with | mk bl bv bst =>
      cases labels
      cases states
      cases tapes
      rfl

theorem init_config (p : ℕ) {q : ℕ} (hq : 0<q) (xs : List Bool) :
    initList (machine p hq) xs = config p hq (some .first) ⟨0,hq⟩ {input := xs} := by
  refine config_ext (a := initList (machine p hq) xs)
    (b := config p hq (some .first) ⟨0,hq⟩ {input := xs}) rfl rfl ?_
  funext k
  cases k <;> rfl

theorem halt_config (p : ℕ) {q : ℕ} (hq : 0<q) (r : Fin q) (xs : List Bool) :
    haltList (machine p hq) xs = config p hq none r {out := xs} := by
  refine config_ext (a := haltList (machine p hq) xs)
    (b := config p hq none r {out := xs}) rfl rfl ?_
  funext k
  cases k <;> rfl


end DensityHeader

#print axioms DensityHeader.Runs.simulate
#print axioms DensityHeader.init_config
#print axioms DensityHeader.halt_config
