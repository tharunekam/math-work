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

namespace DensityHeader
private theorem carry_decomposition (p q i : ℕ) :
    p * (i + 1) = ((p * i) % q + p) + q * ((p * i) / q) := by
  have h := Nat.mod_add_div (p * i) q
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem carry_step (p q i : ℕ) (hq : 0 < q) :
    (p * i) / q + ((p * i) % q + p) / q = p * (i + 1) / q := by
  rw [carry_decomposition p q i, Nat.add_mul_div_left _ _ hq]
  exact Nat.add_comm _ _

theorem carry_mod_step (p q i : ℕ) :
    ((p * i) % q + p) % q = p * (i + 1) % q := by
  rw [carry_decomposition p q i, Nat.add_mul_mod_self_left]

def value : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * value bs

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


end DensityHeader

namespace DensityHeader

def remainderAt (p i : ℕ) {q : ℕ} (hq : 0 < q) : Fin q :=
  ⟨p*i%q, Nat.mod_lt _ hq⟩

def counterStacks (p q i : ℕ) (s : Stacks) (ds : List Bool) (fuel z : ℕ) : Stacks :=
  {s with digits := ds, fuel := List.replicate fuel true, zeros := List.replicate z true,
          unary := List.replicate (p*i/q) true, toHalf := List.replicate (p*i/q) true}

private theorem ones_succ (n : ℕ) (ds : List Bool) :
    List.replicate (n+1) true ++ ds = List.replicate n true ++ true::ds := by
  simp [List.replicate_add,List.append_assoc]

private theorem restore_ticks (p i : ℕ) {q : ℕ} (hq : 0<q) (s : Stacks)
    (ds : List Bool) (f z : ℕ) :
    Runs p hq (z+1) .restore (remainderAt p i hq) (counterStacks p q i s ds f z)
      (some .tick) (remainderAt p (i+1) hq)
        (counterStacks p q (i+1) s (List.replicate z true ++ ds) f 0) := by
  induction z generalizing ds with
  | zero =>
    refine Runs.next ?_ Runs.zero
    have rem := carry_mod_step p q i
    have add : ((p*i)%q+p)/q + p*i/q = p*(i+1)/q :=
      (Nat.add_comm _ _).trans (carry_step p q i hq)
    simp [step,program,Micro.eval,Micro.marks_eval,Stacks.set,Stacks.get,counterStacks,
      remainderAt,rem,add]
  | succ z ih =>
    rw [ones_succ]
    exact Runs.next (by rfl) (ih (true::ds))

private theorem borrow_ticks (p i : ℕ) {q : ℕ} (hq : 0<q) (s : Stacks)
    (ds : List Bool) (f z : ℕ) :
    ∃ n ≤ 2*ds.length+z+2,
      match decWord ds with
      | none => Runs p hq n .borrow (remainderAt p i hq) (counterStacks p q i s ds f z)
          (some .halvingStart) (remainderAt p i hq) (counterStacks p q i s [] f (ds.length+z))
      | some ys => Runs p hq n .borrow (remainderAt p i hq) (counterStacks p q i s ds f z)
          (some .tick) (remainderAt p (i+1) hq)
          (counterStacks p q (i+1) s (List.replicate z true ++ ys) f 0) := by
  induction ds generalizing z with
  | nil =>
    have hs : step p hq (.borrow,remainderAt p i hq,counterStacks p q i s [] f z) =
        (some .halvingStart,remainderAt p i hq,counterStacks p q i s [] f z) := rfl
    exact ⟨1,by simp,by simpa [decWord] using Runs.next hs Runs.zero⟩
  | cons b ds ih =>
    cases b with
    | true =>
      refine ⟨z+1+1,by simp,?_⟩
      exact Runs.next (by rfl) (restore_ticks p i hq s (false::ds) f z)
    | false =>
      obtain ⟨k,hk,tail⟩ := ih (z+1)
      refine ⟨k+1,by simp; omega,?_⟩
      cases he : decWord ds with
      | none =>
        simp only [he] at tail
        simp only [decWord,he,Option.map_none,List.length_cons]
        have eq : ds.length+1+z = ds.length+(z+1) := by omega
        rw [eq]
        exact Runs.next (by rfl) tail
      | some ys =>
        simp only [he] at tail
        simp only [decWord,he,Option.map_some]
        rw [ones_succ] at tail
        exact Runs.next (by rfl) tail

/-- The whole countdown, including immediate underflow on an overlarge fuel supply.
Residual tape lengths are retained for the later cleanup bound. -/
theorem counting_run (p i : ℕ) {q : ℕ} (hq : 0<q) (s : Stacks)
    (ds : List Bool) (fuel : ℕ) :
    ∃ n ≤ (fuel+1)*(2*ds.length+4), ∃ remBits : List Bool, ∃ remFuel remZeros : ℕ,
      remBits.length ≤ ds.length ∧ remFuel ≤ fuel ∧ remZeros ≤ ds.length ∧
      Runs p hq n .tick (remainderAt p i hq) (counterStacks p q i s ds fuel 0)
        (some .halvingStart) (remainderAt p (i+ticks fuel ds) hq)
        (counterStacks p q (i+ticks fuel ds) s remBits remFuel remZeros) := by
  induction fuel generalizing ds i with
  | zero =>
    refine ⟨1,by simp,ds,0,0,le_rfl,le_rfl,Nat.zero_le _,?_⟩
    have hs : step p hq (.tick,remainderAt p i hq,counterStacks p q i s ds 0 0) =
        (some .halvingStart,remainderAt p i hq,counterStacks p q i s ds 0 0) := rfl
    simpa [ticks] using Runs.next hs Runs.zero
  | succ fuel ih =>
    obtain ⟨b,hb,borrow⟩ := borrow_ticks p i hq s ds fuel 0
    have start : step p hq (.tick,remainderAt p i hq,counterStacks p q i s ds (fuel+1) 0) =
        (some .borrow,remainderAt p i hq,counterStacks p q i s ds fuel 0) := rfl
    cases he : decWord ds with
    | none =>
      simp only [he,Nat.add_zero] at borrow
      have low : 1 ≤ fuel+1+1 := by omega
      have left : b+1 ≤ 2*ds.length+4 := by omega
      have right : 2*ds.length+4 ≤ (fuel+1+1)*(2*ds.length+4) := by
        calc
          2*ds.length+4 = 1*(2*ds.length+4) := (Nat.one_mul _).symm
          _ ≤ (fuel+1+1)*(2*ds.length+4) := Nat.mul_le_mul_right _ low
      refine ⟨b+1,Nat.le_trans left right,[],fuel,ds.length,by simp,by omega,le_rfl,?_⟩
      simpa [ticks,he] using Runs.next start borrow
    | some ys =>
      simp only [he,List.replicate_zero,List.nil_append] at borrow
      have hlen := decWord_spec ds
      simp only [he] at hlen
      obtain ⟨c,hc,rs,f,z,hrs,hf,hz,rest⟩ := ih (i+1) ys
      rw [hlen.2] at hc hrs hz
      have eq : i+1+ticks fuel ys = i+ticks (fuel+1) ds := by simp [ticks,he]; omega
      rw [eq] at rest
      have lim : (fuel+1+1)*(2*ds.length+4) =
          (fuel+1)*(2*ds.length+4)+(2*ds.length+4) := Nat.succ_mul _ _
      refine ⟨b+c+1,by omega,rs,f,z,hrs,by omega,hz,?_⟩
      exact Runs.next start (borrow.append rest)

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


namespace DensityHeader
def frame (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true,b]) ++ [false,false]

def unframe : List Bool → List Bool × List Bool
  | true :: b :: rest =>
    let v := unframe rest
    (b :: v.1, v.2)
  | false :: _ :: rest => ([], rest)
  | _ => ([], [])

def preprocess (p q : ℕ) (xs : List Bool) : List Bool :=
  let first := unframe xs
  let body := (unframe first.2).2
  let t := p*ticks body.length first.1 / q
  List.replicate t true ++ [false] ++ frame first.1 ++ frame (Nat.bits t) ++ body


end DensityHeader
namespace DensityHeader

private def frameSteps : List Bool → ℕ
  | [] => 1
  | [false] => 2
  | [true] => 3
  | false :: _ :: _ => 2
  | true :: _ :: xs => frameSteps xs + 2

private theorem frame_bounds : ∀ xs : List Bool,
    frameSteps xs + (unframe xs).2.length ≤ xs.length + 2 ∧
    (unframe xs).1.length ≤ xs.length
  | [] => by decide
  | [false] => by decide
  | [true] => by decide
  | false :: b :: xs => by
    simp only [frameSteps, unframe, List.length_cons, List.length_nil]
    omega
  | true :: b :: xs => by
    obtain ⟨cost, digits⟩ := frame_bounds xs
    simp only [frameSteps, unframe, List.length_cons]
    omega

private def scanStacks (xs rev : List Bool) : Stacks :=
  {input := xs, digitsRev := rev, nRev := rev}

private def bodyStacks (xs rev br fuel : List Bool) : Stacks :=
  {input := xs, digitsRev := rev, nRev := rev, bodyRev := br, fuel := fuel}

private def digitStacks (src dest rev br fuel : List Bool) : Stacks :=
  {digitsRev := src, digits := dest, nRev := rev, bodyRev := br, fuel := fuel}

private theorem scan_first (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) :
    ∀ xs rev : List Bool, Runs p hq (frameSteps xs) .first r (scanStacks xs rev)
      (some .second) r (scanStacks (unframe xs).2 ((unframe xs).1.reverse ++ rev))
  | [], rev => Runs.next rfl Runs.zero
  | [false], rev => Runs.next rfl (Runs.next rfl Runs.zero)
  | [true], rev => Runs.next rfl (Runs.next rfl (Runs.next rfl Runs.zero))
  | false :: b :: xs, rev => Runs.next rfl (Runs.next rfl Runs.zero)
  | true :: b :: xs, rev => by
    have marker : step p hq (.first, r, scanStacks (true :: b :: xs) rev) =
        (some .firstData, r, scanStacks (b :: xs) rev) := rfl
    have datum : step p hq (.firstData, r, scanStacks (b :: xs) rev) =
        (some .first, r, scanStacks xs (b :: rev)) := by cases b <;> rfl
    have tail := scan_first p hq r xs (b :: rev)
    simpa [frameSteps, unframe, List.reverse_cons, List.append_assoc] using
      Runs.next marker (Runs.next datum tail)

private theorem scan_second (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) :
    ∀ xs rev : List Bool, Runs p hq (frameSteps xs) .second r (scanStacks xs rev)
      (some .body) r (scanStacks (unframe xs).2 rev)
  | [], rev => Runs.next rfl Runs.zero
  | [false], rev => Runs.next rfl (Runs.next rfl Runs.zero)
  | [true], rev => Runs.next rfl (Runs.next rfl (Runs.next rfl Runs.zero))
  | false :: b :: xs, rev => Runs.next rfl (Runs.next rfl Runs.zero)
  | true :: b :: xs, rev => by
    have marker : step p hq (.second, r, scanStacks (true :: b :: xs) rev) =
        (some .secondData, r, scanStacks (b :: xs) rev) := rfl
    have datum : step p hq (.secondData, r, scanStacks (b :: xs) rev) =
        (some .second, r, scanStacks xs rev) := rfl
    exact Runs.next marker (Runs.next datum (scan_second p hq r xs rev))

private theorem save_body (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (rev : List Bool)
    (xs : List Bool) : ∀ br fuel : List Bool,
      Runs p hq (xs.length+1) .body r (bodyStacks xs rev br fuel)
        (some .readyDigits) r (bodyStacks [] rev (xs.reverse ++ br)
          (List.replicate xs.length true ++ fuel)) := by
  induction xs with
  | nil => intro br fuel; exact Runs.next rfl Runs.zero
  | cons b xs ih =>
    intro br fuel
    have save : step p hq (.body, r, bodyStacks (b :: xs) rev br fuel) =
        (some .body, r, bodyStacks xs rev (b :: br) (true :: fuel)) := by cases b <;> rfl
    have marks : List.replicate (xs.length+1) true ++ fuel =
        List.replicate xs.length true ++ true :: fuel := by
      rw [List.replicate_add]
      simp [List.append_assoc]
    simpa only [List.reverse_cons, List.length_cons, marks, List.append_assoc,
      List.singleton_append] using Runs.next save (ih (b :: br) (true :: fuel))

private theorem restore_digits (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q)
    (rev br fuel src : List Bool) : ∀ dest : List Bool,
      Runs p hq (src.length+1) .readyDigits r (digitStacks src dest rev br fuel)
        (some .tick) r (digitStacks [] (src.reverse ++ dest) rev br fuel) := by
  induction src with
  | nil => intro dest; exact Runs.next rfl Runs.zero
  | cons b src ih =>
    intro dest
    have move : step p hq (.readyDigits, r, digitStacks (b :: src) dest rev br fuel) =
        (some .readyDigits, r, digitStacks src (b :: dest) rev br fuel) := by cases b <;> rfl
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      Runs.next move (ih (b :: dest))

/-- Both headers and the payload are consumed on arbitrary words, including truncated headers.
The payload length becomes the fuel and the first header is retained in both orders. -/
theorem parse_to_tick (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (xs : List Bool) :
    let ds := (unframe xs).1
    let body := (unframe (unframe xs).2).2
    ∃ m ≤ 2*xs.length+8, Runs p hq m .first r {input := xs} (some .tick) r
      {digits := ds, nRev := ds.reverse, bodyRev := body.reverse,
       fuel := List.replicate body.length true} := by
  dsimp only
  let ds := (unframe xs).1
  let suffix := (unframe xs).2
  let body := (unframe suffix).2
  have one := scan_first p hq r xs []
  simp only [List.append_nil] at one
  have two := scan_second p hq r suffix ds.reverse
  have three := save_body p hq r ds.reverse body [] []
  simp only [List.append_nil] at three
  have four := restore_digits p hq r ds.reverse body.reverse
    (List.replicate body.length true) ds.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at four
  have costOne := (frame_bounds xs).1
  have costTwo := (frame_bounds suffix).1
  have numDigits := (frame_bounds xs).2
  change frameSteps xs + suffix.length ≤ xs.length+2 at costOne
  change frameSteps suffix + body.length ≤ suffix.length+2 at costTwo
  change ds.length ≤ xs.length at numDigits
  refine ⟨((frameSteps xs + frameSteps suffix) + (body.length+1)) + (ds.length+1),
    ?_, ((one.append two).append three).append four⟩
  omega

end DensityHeader
namespace DensityHeader

private def halfStacks (s : Stacks) (todo paired : ℕ) (rev : List Bool) : Stacks :=
  {s with toHalf := List.replicate todo true, half := List.replicate paired true, tRev := rev}

private theorem scanPairs (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks)
    (goal : Option Phase) (r' : Fin q) (s' : Stacks) (k : ℕ) (rev : List Bool) :
    ∀ t h : ℕ, Runs p hq k .restoreHalf r
      (halfStacks s 0 (h + t / 2) (decide (t % 2 = 1) :: rev)) goal r' s' →
      Runs p hq (k + t + 1) .pairEven r (halfStacks s t h rev) goal r' s'
  | 0, h, cont => by
    have e : step p hq (.pairEven, r, halfStacks s 0 h rev) =
        (some .restoreHalf, r, halfStacks s 0 h (false :: rev)) := rfl
    exact Runs.next e cont
  | 1, h, cont => by
    have e : step p hq (.pairEven, r, halfStacks s 1 h rev) =
        (some .pairOdd, r, halfStacks s 0 h rev) := rfl
    have o : step p hq (.pairOdd, r, halfStacks s 0 h rev) =
        (some .restoreHalf, r, halfStacks s 0 h (true :: rev)) := rfl
    exact Runs.next e (Runs.next o cont)
  | t + 2, h, cont => by
    have e : step p hq (.pairEven, r, halfStacks s (t + 2) h rev) =
        (some .pairOdd, r, halfStacks s (t + 1) h rev) := rfl
    have o : step p hq (.pairOdd, r, halfStacks s (t + 1) h rev) =
        (some .pairEven, r, halfStacks s t (h + 1) rev) := rfl
    apply Runs.next e
    apply Runs.next o
    apply scanPairs p hq r s goal r' s' k rev t (h + 1)
    have hm : (t + 2) % 2 = t % 2 := by omega
    have hd : h + (t + 2) / 2 = (h + 1) + t / 2 := by omega
    simpa only [hm, hd] using cont

private theorem restoreUnary (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks)
    (goal : Option Phase) (r' : Fin q) (s' : Stacks) (k : ℕ) (rev : List Bool)
    (h : ℕ) : ∀ a : ℕ, Runs p hq k .halvingStart r (halfStacks s (a + h) 0 rev) goal r' s' →
      Runs p hq (k + h + 1) .restoreHalf r (halfStacks s a h rev) goal r' s' := by
  induction h with
  | zero =>
    intro a cont
    have e : step p hq (.restoreHalf, r, halfStacks s a 0 rev) =
        (some .halvingStart, r, halfStacks s a 0 rev) := rfl
    exact Runs.next e cont
  | succ h ih =>
    intro a cont
    have e : step p hq (.restoreHalf, r, halfStacks s a (h + 1) rev) =
        (some .restoreHalf, r, halfStacks s (a + 1) h rev) := rfl
    apply Runs.next e
    apply ih (a + 1)
    have hh : a + (h + 1) = (a + 1) + h := by omega
    simpa only [hh] using cont

private theorem halveToBits (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks)
    (t : ℕ) : ∀ rev : List Bool, ∃ k ≤ 6 * t + 1,
      Runs p hq k .halvingStart r (halfStacks s t 0 rev)
        (some .bodyOut) r (halfStacks s 0 0 ((Nat.bits t).reverse ++ rev)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro rev
    by_cases zero : t = 0
    · subst t
      have e : step p hq (.halvingStart, r, halfStacks s 0 0 rev) =
          (some .bodyOut, r, halfStacks s 0 0 rev) := rfl
      refine ⟨1, by decide, ?_⟩
      simp only [Nat.zero_bits, List.reverse_nil, List.nil_append]
      exact Runs.next e Runs.zero
    · have lt : t / 2 < t := Nat.div_lt_self (by omega) (by decide)
      let b := decide (t % 2 = 1)
      let dest := halfStacks s 0 0 ((Nat.bits t).reverse ++ rev)
      have digits : (Nat.bits t).reverse ++ rev = (Nat.bits (t / 2)).reverse ++ b :: rev := by
        rw [bits_halve zero]
        simp [b, List.append_assoc]
      obtain ⟨k, bound, nextRun⟩ := ih (t / 2) lt (b :: rev)
      have tail : Runs p hq k .halvingStart r (halfStacks s (0 + t / 2) 0 (b :: rev))
          (some .bodyOut) r dest := by
        simpa only [Nat.zero_add, dest, digits] using nextRun
      have restore := restoreUnary p hq r s (some .bodyOut) r dest k (b :: rev) (t / 2) 0 tail
      have pass := scanPairs p hq r s (some .bodyOut) r dest (k + t / 2 + 1) rev t 0
      have scanned : Runs p hq (k + t / 2 + 1 + t + 1) .pairEven r (halfStacks s t 0 rev)
          (some .bodyOut) r dest := pass (by simpa only [Nat.zero_add] using restore)
      have entrance : step p hq (.halvingStart, r, halfStacks s t 0 rev) =
          (some .pairEven, r, halfStacks s t 0 rev) := by
        cases t with
        | zero => contradiction
        | succ t => rfl
      exact ⟨k + t / 2 + 1 + t + 1 + 1, by omega, Runs.next entrance scanned⟩

/-- Unary-to-binary conversion consumes the two working tapes, prepends exactly the reverse
canonical digits to the output stack and takes at most six moves per unary mark plus one. -/
theorem halving_run (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks) (t : ℕ) :
    ∃ k ≤ 6 * t + 1,
      Runs p hq k .halvingStart r {s with toHalf := List.replicate t true, half := []}
        (some .bodyOut) r {s with toHalf := [], half := [], tRev := (Nat.bits t).reverse ++ s.tRev} :=
  halveToBits p hq r s t s.tRev

end DensityHeader
namespace DensityHeader

private theorem copyBodyOut (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks)
    (xs os : List Bool) :
    Runs p hq (xs.length + 1) .bodyOut r {s with bodyRev := xs, out := os} (some .tOut) r
      {s with bodyRev := [], out := false :: false :: (xs.reverse ++ os)} := by
  induction xs generalizing os with
  | nil => exact Runs.next (by rfl) Runs.zero
  | cons b bs ih =>
    have e : step p hq (.bodyOut, r, {s with bodyRev := b :: bs, out := os}) =
        (some .bodyOut, r, {s with bodyRev := bs, out := b :: os}) := by cases b <;> rfl
    simpa [List.append_assoc] using Runs.next e (ih (b :: os))

private def digitOutput (target : Bool) (s : Stacks) (xs os : List Bool) : Stacks :=
  if target then {s with tRev := xs, out := os} else {s with nRev := xs, out := os}

private def recordEnd (target : Bool) (os : List Bool) : List Bool :=
  if target then false :: false :: os else false :: os

private theorem copyDigitsOut (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks)
    (target : Bool) (xs os : List Bool) :
    Runs p hq (xs.length + 1) (if target then .tOut else .nOut) r (digitOutput target s xs os)
      (some (if target then .nOut else .budgetOut)) r
      (digitOutput target s [] (recordEnd target
        (xs.reverse.flatMap (fun b => [true, b]) ++ os))) := by
  induction xs generalizing os with
  | nil => cases target <;> exact Runs.next (by rfl) Runs.zero
  | cons b bs ih =>
    have e : step p hq ((if target then .tOut else .nOut), r, digitOutput target s (b :: bs) os) =
        (some (if target then .tOut else .nOut), r, digitOutput target s bs (true :: b :: os)) := by
      cases target <;> cases b <;> rfl
    simpa [List.append_assoc] using Runs.next e (ih (true :: b :: os))

private theorem copyBudgetOut (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (s : Stacks)
    (t : ℕ) (os : List Bool) :
    Runs p hq (t + 1) .budgetOut r {s with unary := List.replicate t true, out := os}
      (some .clear) r {s with unary := [], out := List.replicate t true ++ os} := by
  induction t generalizing os with
  | zero => exact Runs.next (by rfl) Runs.zero
  | succ t ih =>
    have e : step p hq (.budgetOut, r, {s with unary := List.replicate (t + 1) true, out := os}) =
        (some .budgetOut, r, {s with unary := List.replicate t true, out := true :: os}) := rfl
    have push : List.replicate (t + 1) true ++ os = List.replicate t true ++ true :: os := by
      rw [List.replicate_add, List.append_assoc]
      rfl
    rw [push]
    exact Runs.next e (ih (true :: os))

private def clearState (f z d os : List Bool) : Stacks :=
  {fuel := f, zeros := z, digits := d, out := os}

private theorem clearAction (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (f z d os : List Bool) :
    step p hq (.clear, r, clearState f z d os) =
      ((if f.isEmpty && z.isEmpty && d.isEmpty then none else some .clear),
        r, clearState f.tail z.tail d.tail os) := by
  have view (xs : List Bool) :
      xs = [] ∨ (∃ tail, xs = false :: tail) ∨ ∃ tail, xs = true :: tail := by
    cases xs with
    | nil => exact Or.inl rfl
    | cons b tail =>
      cases b with
      | false => exact Or.inr (Or.inl ⟨tail, rfl⟩)
      | true => exact Or.inr (Or.inr ⟨tail, rfl⟩)
  rcases view f with rfl | ⟨fs, rfl⟩ | ⟨fs, rfl⟩ <;>
    rcases view z with rfl | ⟨zs, rfl⟩ | ⟨zs, rfl⟩ <;>
    rcases view d with rfl | ⟨ds, rfl⟩ | ⟨ds, rfl⟩ <;> rfl

private theorem clearOutput (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q) (os : List Bool)
    (n : ℕ) : ∀ f z d : List Bool, f.length + z.length + d.length = n →
      ∃ k ≤ n + 1, Runs p hq k .clear r (clearState f z d os) none r (clearState [] [] [] os) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f z d total
    by_cases empty : f = [] ∧ z = [] ∧ d = []
    · rcases empty with ⟨rfl, rfl, rfl⟩
      exact ⟨1, by omega, Runs.halt (by rfl)⟩
    · have nonempty : (f.isEmpty && z.isEmpty && d.isEmpty) = false := by
        cases f <;> cases z <;> cases d <;> simp_all
      have falls : f.tail.length + z.tail.length + d.tail.length < n := by
        cases f <;> cases z <;> cases d <;> simp_all <;> omega
      obtain ⟨k, hk, nextRun⟩ := ih _ falls f.tail z.tail d.tail rfl
      have e := clearAction p hq r f z d os
      rw [nonempty] at e
      exact ⟨k + 1, by omega, Runs.next e nextRun⟩

/-- The complete output and cleanup phase preserves the canonical framed header and the body.
The three private buffers may contain arbitrary data when cleanup starts. -/
theorem output_run (p : ℕ) {q : ℕ} (hq : 0 < q) (r : Fin q)
    (nBits tBits body f z d : List Bool) (t : ℕ) :
    ∃ k ≤ body.length + tBits.length + nBits.length + t + f.length + z.length + d.length + 5,
      Runs p hq k .bodyOut r
        { nRev := nBits.reverse
          tRev := tBits.reverse
          bodyRev := body.reverse
          unary := List.replicate t true
          fuel := f
          zeros := z
          digits := d }
        none r {out := List.replicate t true ++ [false] ++ frame nBits ++ frame tBits ++ body} := by
  let s : Stacks :=
    { nRev := nBits.reverse
      tRev := tBits.reverse
      unary := List.replicate t true
      fuel := f
      zeros := z
      digits := d }
  let s₁ : Stacks := {s with bodyRev := [], out := false :: false :: body}
  let s₂ : Stacks := {s₁ with tRev := [], out := false :: false :: (frame tBits ++ body)}
  let s₃ : Stacks := {s₂ with nRev := [], out := false :: (frame nBits ++ frame tBits ++ body)}
  let os := List.replicate t true ++ [false] ++ frame nBits ++ frame tBits ++ body
  have rb : Runs p hq (body.length + 1) .bodyOut r {s with bodyRev := body.reverse}
      (some .tOut) r s₁ := by
    simpa only [s, s₁, List.length_reverse, List.reverse_reverse, List.append_nil] using
      copyBodyOut p hq r s body.reverse []
  have rt : Runs p hq (tBits.length + 1) .tOut r s₁ (some .nOut) r s₂ := by
    simpa [s, s₁, s₂, digitOutput, recordEnd, frame, List.append_assoc] using
      copyDigitsOut p hq r s₁ true tBits.reverse (false :: false :: body)
  have rn : Runs p hq (nBits.length + 1) .nOut r s₂ (some .budgetOut) r s₃ := by
    simpa [s, s₁, s₂, s₃, digitOutput, recordEnd, frame, List.append_assoc] using
      copyDigitsOut p hq r s₂ false nBits.reverse (false :: false :: (frame tBits ++ body))
  have ru : Runs p hq (t + 1) .budgetOut r s₃ (some .clear) r (clearState f z d os) := by
    simpa [s, s₁, s₂, s₃, os, clearState, List.append_assoc] using
      copyBudgetOut p hq r s₃ t (false :: (frame nBits ++ frame tBits ++ body))
  obtain ⟨k, hk, rc⟩ := clearOutput p hq r os _ f z d rfl
  refine ⟨(body.length + 1) + ((tBits.length + 1) + ((nBits.length + 1) + ((t + 1) + k))), ?_, ?_⟩
  · omega
  · exact rb.append (rt.append (rn.append (ru.append rc)))

end DensityHeader
namespace DensityHeader

private theorem unframe_size : ∀ xs : List Bool,
    (unframe xs).1.length + (unframe xs).2.length ≤ xs.length
  | [] => by decide
  | [b] => by cases b <;> decide
  | false :: _ :: xs => by simp [unframe]; omega
  | true :: b :: xs => by
    have ih := unframe_size xs
    simp only [unframe,List.length_cons]
    omega

private theorem bitLength (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; rw [Nat.zero_bits]; decide
    · have half := Nat.div_lt_self (by omega : 0<n) (by decide : 1<2)
      have h := ih (n/2) half
      rw [bits_halve hn,List.length_cons]
      omega

private theorem bounded_trace (p : ℕ) {q : ℕ} (hq : 0<q) (xs : List Bool) :
    ∃ n ≤ 32*(p+1)*(xs.length+1)^2, ∃ r : Fin q,
      Runs p hq n .first ⟨0,hq⟩ {input := xs} none r {out := preprocess p q xs} := by
  let ds := (unframe xs).1
  let suffix := (unframe xs).2
  let body := (unframe suffix).2
  let t := p*ticks body.length ds/q
  let r₀ : Fin q := ⟨0,hq⟩
  let r := remainderAt p (ticks body.length ds) hq
  let saved : Stacks := {nRev := ds.reverse,bodyRev := body.reverse}
  obtain ⟨a,ha,read⟩ := parse_to_tick p hq r₀ xs
  obtain ⟨b,hb,rd,f,z,hrd,hf,hz,count⟩ := counting_run p 0 hq saved ds body.length
  have rzero : remainderAt p 0 hq = r₀ := by apply Fin.ext; simp [r₀,remainderAt]
  simp only [counterStacks,Nat.zero_add,Nat.mul_zero,Nat.zero_div,List.replicate_zero,rzero] at count
  let later : Stacks := {
    nRev := ds.reverse
    bodyRev := body.reverse
    digits := rd
    fuel := List.replicate f true
    zeros := List.replicate z true
    unary := List.replicate t true }
  obtain ⟨c,hc,half⟩ := halving_run p hq r later t
  simp only [later,List.append_nil] at half
  obtain ⟨d,hd,write⟩ := output_run p hq r ds (Nat.bits t) body
    (List.replicate f true) (List.replicate z true) rd t
  simp only [List.length_replicate] at hd
  have seq := ((read.append count).append half).append write
  refine ⟨a+b+c+d,?_,r,?_⟩
  · have du := unframe_size xs
    have bu := unframe_size suffix
    change ds.length+suffix.length ≤ xs.length at du
    change (unframe suffix).1.length+body.length ≤ suffix.length at bu
    have bl : body.length ≤ xs.length := by omega
    have dl : ds.length ≤ xs.length := by omega
    have boundb : b ≤ (xs.length+1)*(2*xs.length+4) :=
      Nat.le_trans hb (Nat.mul_le_mul (by omega) (by omega))
    have ticksBound : ticks body.length ds ≤ xs.length := by rw [ticks_eq]; exact Nat.le_trans (Nat.min_le_left _ _) bl
    have ts : t ≤ p*xs.length :=
      Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left p ticksBound)
    have ht := bitLength t
    let S := (xs.length+1)^2
    have Sdef : S = (xs.length+1)*(xs.length+1) := by simp [S,Nat.pow_succ]
    have large : xs.length+1 ≤ S := by
      rw [Sdef]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (xs.length+1) (show 1 ≤ xs.length+1 by omega)
    have bigb : b ≤ 4*S := by
      rw [Sdef, Nat.mul_left_comm 4]
      exact Nat.le_trans boundb (Nat.mul_le_mul_left _ (by omega))
    have pt : t ≤ p*S := Nat.le_trans ts (Nat.mul_le_mul_left p (by omega))
    have total : a+b+c+d ≤ 8*(p*S)+32*S := by omega
    apply Nat.le_trans total
    change 8*(p*S)+32*S ≤ 32*(p+1)*S
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc]
    omega
  · simpa only [preprocess] using seq

end DensityHeader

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


structure TestPolynomial (R : Type) where
  eval : R → R
structure TestEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
def TestEquiv.refl (α : Type) : TestEquiv α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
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
  inputAlphabet : TestEquiv (tm.Γ tm.k₀) Γ₀
  /-- the output alphabet is equivalent to `Γ₁` -/
  outputAlphabet : TestEquiv (tm.Γ tm.k₁) Γ₁

structure TM2ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
  (f : α → β) extends TM2ComputableAux αΓ βΓ where
  /-- a polynomial time function -/
  time : TestPolynomial ℕ
  /-- proof that this machine outputs `f` in at most `time(input.length)` steps -/
  outputsFun :
    ∀ a,
      TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea a))
        (Option.some ((List.map outputAlphabet.invFun) (eb (f a))))
        (time.eval (ea a).length)


end Turing
namespace DensityHeader
open Turing
theorem polytime_of_runs (p : ℕ) {q : ℕ} (hq : 0 < q) (f : List Bool → List Bool)
    (P : TestPolynomial ℕ) (h : ∀ xs, ∃ n ≤ P.eval xs.length, ∃ r : Fin q,
      Runs p hq n .first ⟨0,hq⟩ {input := xs} none r {out := f xs}) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id f) := by
  refine ⟨{
    tm := machine p hq
    inputAlphabet := TestEquiv.refl _
    outputAlphabet := TestEquiv.refl _
    time := P
    outputsFun := ?_ }⟩
  intro xs
  let witness := h xs
  let n := witness.choose
  have hn := witness.choose_spec.1
  let rr := witness.choose_spec.2
  let r := rr.choose
  have hr := rr.choose_spec.simulate
  change TM2OutputsInTime (machine p hq) (xs.map id) (some ((f xs).map id)) (P.eval xs.length)
  have transport (u v : List Bool) (hu : u = xs) (hv : v = f xs) :
      TM2OutputsInTime (machine p hq) u (some v) (P.eval xs.length) := by
    subst u
    subst v
    refine ⟨⟨n, ?_⟩, hn⟩
    change simulate (machine p hq) n (initList (machine p hq) xs) (haltList (machine p hq) (f xs))
    rw [init_config,halt_config p hq r]
    exact hr
  exact transport (xs.map (id : Bool → Bool)) ((f xs).map (id : Bool → Bool))
    (List.map_id _) (List.map_id _)

end DensityHeader
namespace OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
def encNat (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [true,b]) ++ [false,false]
end OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

namespace DensityHeader
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
theorem unframe_frame (bits suffix : List Bool) :
    unframe (frame bits ++ suffix) = (bits,suffix) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change (fun v : List Bool × List Bool => (b::v.1,v.2))
        (unframe (frame bs ++ suffix)) = (b::bs,suffix)
    rw [ih]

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

theorem preprocess_counts (p q d n : ℕ) (body : List Bool) (nb : n ≤ body.length) :
    preprocess p q (encNat n ++ encNat (d*n) ++ body) =
      List.replicate (p*n/q) true ++ [false] ++ encNat n ++ encNat (p*n/q) ++ body := by
  have enc (x : ℕ) : encNat x = frame (Nat.bits x) := rfl
  simp only [enc, preprocess, List.append_assoc, unframe_frame, ticks_eq, value_bits,
    Nat.min_eq_right nb]



theorem integrated (p : Nat) {q : Nat} (hq : 0 < q) :
    ∃ g : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id g) ∧
        ∀ (d n : Nat) (body : List Bool), n ≤ body.length →
          g (encNat n ++ encNat (d*n) ++ body) =
             List.replicate (p*n/q) true ++ [false] ++ encNat n ++ encNat (p*n/q) ++ body := by
  refine ⟨preprocess p q, ?_, preprocess_counts p q⟩
  apply polytime_of_runs p hq (preprocess p q) ⟨fun L => 32*(p+1)*(L+1)^2⟩
  exact bounded_trace p hq
end DensityHeader
#print axioms DensityHeader.integrated
