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
        by_cases e : n%2=1
        · simp [e]
        · simp [e]
          omega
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
    | true => simp [decWord, value]; omega
    | false =>
      cases h : decWord bs with
      | none =>
        simp [h] at ih
        simp [decWord, h, value, ih]
      | some ys =>
        simp [h] at ih
        obtain ⟨hv,hl⟩ := ih
        simp [decWord, h, value, hl, hv]; omega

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
namespace OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
def encInst {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) : List Bool :=
  encNat n ++ encNat m ++
    (List.finRange m).flatMap (fun j =>
      (List.finRange 3).flatMap (fun k => (I j k).2 :: encNat (I j k).1))

end OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
namespace DensityUniform

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-- The list interface between the self-delimited header and the clause scanner. -/
private def clauses {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) : List (Fin 3 → ℕ × Bool) :=
  (List.finRange m).map fun j i => ((I j i).1.val, (I j i).2)

private theorem encoding {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    encInst I = encNat n ++ encNat m ++ (clauses I).flatMap ClausePrefix.clause := by
  simp only [encInst, clauses, ClausePrefix.clause, List.flatMap_map]

private theorem payload_size (cs : List (Fin 3 → ℕ × Bool)) :
    cs.length ≤ (cs.flatMap ClausePrefix.clause).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have nonempty : 0 < (ClausePrefix.clause c).length := by
      rw [ClausePrefix.clause_expand]
      exact Nat.succ_pos _
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem take_clauses {n m t : ℕ} (ht : t ≤ m) (I : Fin m → Fin 3 → Fin n × Bool) :
    (clauses I).take t = clauses (fun j : Fin t => I (Fin.castLE ht j)) := by
  apply List.ext_getElem
  · simp [clauses, Nat.min_eq_left ht]
  · intro i hi hj
    simp [clauses, List.getElem_finRange, Fin.castLE]


theorem natural_crop (d D : ℕ) (hpos : 0 < D) (enough : d ≤ D) (n : ℕ)
    (I : Fin (D*n) → Fin 3 → Fin n × Bool) :
    ClausePrefix.parse (DensityHeader.preprocess d 1 (encInst I)) =
      encInst (fun j : Fin (d*n) => I (Fin.castLE (Nat.mul_le_mul_right n enough) j)) := by
  let cs := clauses I
  let e := ClausePrefix.clause
  have le := Nat.mul_le_mul_right n enough
  have len : cs.length = D*n := by simp [cs,clauses]
  have nle : n ≤ (cs.flatMap e).length :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_right n hpos : n ≤ D*n)
      (len ▸ payload_size cs)
  have header := DensityHeader.preprocess_counts d 1 D n (cs.flatMap e) nle
  simp only [Nat.div_one] at header
  calc
    ClausePrefix.parse (DensityHeader.preprocess d 1 (encInst I)) =
        ClausePrefix.parse (List.replicate (d*n) true ++ [false] ++ encNat n ++ encNat (d*n) ++ cs.flatMap e) := by
          rw [encoding I]; exact congrArg ClausePrefix.parse header
    _ = encNat n ++ encNat (d*n) ++ (cs.take (d*n)).flatMap e :=
      ClausePrefix.correct n (d*n) cs (by simpa only [len] using le)
    _ = encInst (fun j : Fin (d*n) => I (Fin.castLE le j)) := by
      rw [encoding (fun j : Fin (d*n) => I (Fin.castLE le j)), ← take_clauses le I]

end DensityUniform

namespace DensityUniform
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
theorem uniform_all_with_composition
    (P : (List Bool → List Bool) → Prop) (T : (List Bool → Bool) → Prop)
    (pp : ∀ (g h : List Bool → List Bool), P g → P h → P (h ∘ g))
    (pt : ∀ (g : List Bool → List Bool) (h : List Bool → Bool), P g → T h → T (h ∘ g))
    (header : ∀ d, P (DensityHeader.preprocess d 1)) (parser : P ClausePrefix.parse)
    (d : Nat) (hd : 0 < d) (f : List Bool → Bool) (hf : T f) :
    ∃ g, T g ∧ ∀ D (enough : d ≤ D) (n : Nat) (I : Fin (D*n) → Fin 3 → Fin n × Bool),
      g (encInst I) = f (encInst (fun j : Fin (d*n) => I (Fin.castLE (Nat.mul_le_mul_right n enough) j))) := by
  let pre := DensityHeader.preprocess d 1
  let clip := ClausePrefix.parse ∘ pre
  refine ⟨f ∘ clip,pt clip f (pp pre ClausePrefix.parse (header d) parser) hf,?_⟩
  intro D enough n I
  exact congrArg f (natural_crop d D (Nat.lt_of_lt_of_le hd enough) enough n I)
end DensityUniform
#print axioms DensityUniform.natural_crop
#print axioms DensityUniform.uniform_all_with_composition
