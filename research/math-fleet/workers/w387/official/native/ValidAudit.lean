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

namespace Nat
def bits : Nat → List Bool
  | 0 => []
  | n+1 => decide ((n+1)%2=1) :: bits ((n+1)/2)
termination_by n => n
decreasing_by omega
theorem zero_bits : bits 0 = [] := by rw [bits]
end Nat
namespace DensityHeader
theorem bits_halve {n : ℕ} (hn : n ≠ 0) :
    Nat.bits n = decide (n%2=1) :: Nat.bits (n/2) := by
  cases n with
  | zero => contradiction
  | succ n => rw [Nat.bits]
end DensityHeader

namespace Nat
@[elab_as_elim] theorem strong_induction_on {p : Nat → Prop} (n : Nat)
    (h : ∀ n, (∀ m, m < n → p m) → p n) : p n := Nat.strongRecOn n h
end Nat

namespace OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
def encNat (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [true,b]) ++ [false,false]
end OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
namespace DensityHeader

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

def frame (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true,b]) ++ [false,false]

def unframe : List Bool → List Bool × List Bool
  | true :: b :: rest =>
    let v := unframe rest
    (b :: v.1, v.2)
  | false :: _ :: rest => ([], rest)
  | _ => ([], [])

theorem unframe_frame (bits suffix : List Bool) :
    unframe (frame bits ++ suffix) = (bits,suffix) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change (fun v : List Bool × List Bool => (b::v.1,v.2))
        (unframe (frame bs ++ suffix)) = (b::bs,suffix)
    rw [ih]

def value : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * value bs

theorem value_bits (n : ℕ) : value (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n; rw [Nat.zero_bits]; rfl
    · have half : n/2 < n := Nat.div_lt_self (by omega) (by decide)
      have bit : (if decide (n%2=1) then 1 else 0) = n%2 := by
        have hb := Nat.mod_lt n (by decide : 0<2)
        by_cases e : n%2=1 <;> simp [e] <;> omega
      rw [bits_halve hz]
      change (if decide (n%2=1) then 1 else 0) + 2 * value (Nat.bits (n/2)) = n
      rw [bit, ih _ half]
      exact Nat.mod_add_div n 2

/-- Subtract one at fixed width, reporting underflow if all bits are zero. -/
def decWord : List Bool → Option (List Bool)
  | [] => none
  | true::bits => some (false::bits)
  | false::bits => (decWord bits).map (true :: ·)

theorem decWord_spec (bits : List Bool) :
    match decWord bits with
    | none => value bits=0
    | some ys => value bits=value ys+1 ∧ ys.length=bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [decWord, value] <;> omega
    | false =>
      cases h : decWord bs with
      | none =>
        simp [h] at ih
        simp [decWord, h, value, ih]
      | some ys =>
        simp [h] at ih
        obtain ⟨hv,hl⟩ := ih
        simp [decWord, h, value, hl, hv] <;> omega

/-- Each attempt consumes one payload byte, including on malformed inputs. -/
def ticks : ℕ → List Bool → ℕ
  | 0, _ => 0
  | fuel+1, bs =>
    match decWord bs with
    | none => 0
    | some ys => ticks fuel ys + 1

theorem ticks_eq (fuel : ℕ) (bs : List Bool) :
    ticks fuel bs = min fuel (value bs) := by
  induction fuel generalizing bs with
  | zero => simp [ticks]
  | succ fuel ih =>
    have spec := decWord_spec bs
    cases h : decWord bs with
    | none =>
      simp [h] at spec
      simp [ticks,h,spec]
    | some ys =>
      simp [h] at spec
      simp only [ticks,h,ih,spec.1]
      omega

def preprocess (p q : ℕ) (xs : List Bool) : List Bool :=
  let first := unframe xs
  let body := (unframe first.2).2
  let t := p*ticks body.length first.1 / q
  List.replicate t true ++ [false] ++ frame first.1 ++ frame (Nat.bits t) ++ body

theorem preprocess_counts (p q d n : ℕ) (body : List Bool) (nb : n ≤ body.length) :
    preprocess p q (encNat n ++ encNat (d*n) ++ body) =
      List.replicate (p*n/q) true ++ [false] ++ encNat n ++ encNat (p*n/q) ++ body := by
  have enc (x : ℕ) : encNat x = frame (Nat.bits x) := rfl
  simp only [enc, preprocess, List.append_assoc, unframe_frame, ticks_eq, value_bits,
    Nat.min_eq_right nb]


end DensityHeader

#print axioms DensityHeader.preprocess_counts
