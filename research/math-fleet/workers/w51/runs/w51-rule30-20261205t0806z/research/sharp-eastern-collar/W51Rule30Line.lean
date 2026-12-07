import Std

/-! The seven-cell, four-tick ether is the spatial translation by three of
WolframInstitute/Rule30PrizeKit's Rule30Ether.etherTable. The finite truth
tables below use the original Rule 30 update at every cell and time phase. -/
namespace W51.Rule30Line

def rule (left center right : Bool) : Bool := left != (center || right)

def IsRule30 (u : Nat → Int → Bool) : Prop :=
  ∀ t x, u (t+1) x = rule (u t (x-1)) (u t x) (u t (x+1))

def whole (r : Int → Bool) : Nat → Int → Bool
  | 0, x => r x
  | t+1, x => rule (whole r t (x-1)) (whole r t x) (whole r t (x+1))

private def code : Nat → Nat
  | 0 => 64 | 1 => 97 | 2 => 50 | _ => 95

def ether (t : Nat) (x : Int) : Bool := (code (t%4)).testBit (x%7).toNat

private theorem finite_tile : ∀ t : Fin 4, ∀ x : Fin 7,
    (code ((t.val+1)%4)).testBit x.val =
    rule ((code t.val).testBit ((x.val+6)%7)) ((code t.val).testBit x.val)
      ((code t.val).testBit ((x.val+1)%7)) := by decide +kernel

theorem ether_rule : IsRule30 ether := by
  intro t x
  let j : Fin 7 := ⟨(x%7).toNat, by omega⟩
  have h := finite_tile ⟨t%4, by omega⟩ j
  change (code ((t%4+1)%4)).testBit (x%7).toNat =
    rule ((code (t%4)).testBit (((x%7).toNat+6)%7)) ((code (t%4)).testBit (x%7).toNat)
      ((code (t%4)).testBit (((x%7).toNat+1)%7)) at h
  simpa only [ether, show (t+1)%4=(t%4+1)%4 by omega,
    show ((x-1)%7).toNat=((x%7).toNat+6)%7 by omega,
    show ((x+1)%7).toNat=((x%7).toNat+1)%7 by omega] using h

theorem ether_center (t : Nat) : ether t 0 = decide (t%2=1) := by
  have table : ∀ j : Fin 4, (code j.val).testBit 0 = decide (j.val%2=1) := by decide +kernel
  have h := table ⟨t%4, by omega⟩
  change (code (t%4)).testBit 0 = decide ((t%4)%2=1) at h
  simpa only [ether, show (t%4)%2=t%2 by omega] using h

theorem ether_next (t : Nat) (white : t%2=0) : ether t 1 = decide (t%4=2) := by
  have table : ∀ j : Fin 4, j.val%2=0 →
      (code j.val).testBit 1 = decide (j.val=2) := by decide +kernel
  exact table ⟨t%4, by omega⟩ (by omega)

theorem ether_west (j : Nat) : ether 0 (-(j:Int)) = decide (j%7=1) := by
  have table : ∀ k : Fin 7, (code 0).testBit k.val = decide (k.val=6) := by decide +kernel
  have h := table ⟨((-(j:Int))%7).toNat, by omega⟩
  change (code 0).testBit ((-(j:Int))%7).toNat = decide (((-(j:Int))%7).toNat=6) at h
  unfold ether
  rw [h]
  by_cases rem : j%7=1
  · simp only [decide_eq_true rem, decide_eq_true (show ((-(j:Int))%7).toNat=6 by omega)]
  · simp only [decide_eq_false rem, decide_eq_false (show ((-(j:Int))%7).toNat≠6 by omega)]

private theorem permutive {a b : Bool} (h : a ≠ b) (c d : Bool) :
    rule a c d ≠ rule b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rule]

/-- The easternmost difference between two rows moves one site east per tick. -/
theorem front {u v : Nat → Int → Bool} (hu : IsRule30 u) (hv : IsRule30 v) (a : Int)
    (neq : u 0 a ≠ v 0 a) (same : ∀ x, a < x → u 0 x = v 0 x) (t : Nat) :
    u t (a+t) ≠ v t (a+t) ∧ ∀ x, a+t < x → u t x = v t x := by
  induction t with
  | zero => simpa only [Int.natCast_zero, Int.add_zero] using And.intro neq same
  | succ t ih =>
    constructor
    · have left : (a+(t+1:Nat))-1 = a+t := by omega
      rw [hu, hv, left, ih.2 (a+(t+1:Nat)) (by omega),
        ih.2 ((a+(t+1:Nat))+1) (by omega)]
      exact permutive ih.1 _ _
    · intro x hx
      rw [hu, hv, ih.2 (x-1) (by omega), ih.2 x (by omega), ih.2 (x+1) (by omega)]

private theorem right_cone {u v : Nat → Int → Bool} (hu : IsRule30 u) (hv : IsRule30 v) (a : Int)
    (same : ∀ x, a < x → u 0 x = v 0 x) (t : Nat) :
    ∀ x, a+t < x → u t x = v t x := by
  induction t with
  | zero => simpa only [Int.natCast_zero, Int.add_zero] using same
  | succ t ih =>
    intro x hx
    rw [hu, hv, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]

/-- Two spacetime histories with a common eastern initial half have the same first
N column readings iff their N western initial bits agree, counting the column itself. -/
theorem prefix_equivalence {u v : Nat → Int → Bool} (hu : IsRule30 u) (hv : IsRule30 v)
    (i : Int) (right : ∀ x, i < x → u 0 x = v 0 x) (N : Nat) :
    (∀ t < N, u t i = v t i) ↔
    ∀ j < N, u 0 (i-(j:Int)) = v 0 (i-(j:Int)) := by
  constructor
  · intro trace j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro within
      apply Classical.byContradiction
      intro unequal
      have near (x : Int) (open_range : i-(j:Int) < x) : u 0 x = v 0 x := by
        by_cases eastern : i < x
        · exact right x eastern
        · let k := (i-x).toNat
          have smaller : k < j := by dsimp [k]; omega
          have eq : i-(k:Int) = x := by dsimp [k]; omega
          simpa only [eq] using ih k smaller (by omega)
      have mismatch := (front hu hv (i-j) unequal near j).1
      rw [show i-(j:Int)+(j:Int)=i by omega] at mismatch
      exact mismatch (trace j within)
  · intro seed t inside
    have agree (x : Int) (hx : i-(N:Int) < x) : u 0 x = v 0 x := by
      by_cases eastern : i < x
      · exact right x eastern
      · let k := (i-x).toNat
        have smaller : k < N := by dsimp [k]; omega
        have eq : i-(k:Int) = x := by dsimp [k]; omega
        simpa only [eq] using seed k smaller
    exact right_cone hu hv (i-N) agree t i (by omega)

theorem translated (u : Nat → Int → Bool) (h : IsRule30 u) (A : Nat) (i : Int)
    (t : Nat) (x : Int) : whole (fun z => u A (i+z)) t x = u (A+t) (i+x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [whole, show A+(t+1) = (A+t)+1 by omega, h, ih, ih, ih]
    congr 2 <;> omega

private def cut (r : Int → Bool) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => r i :: cut r (i+1) n

private def next : List Bool → List Bool
  | a :: b :: c :: xs => rule a b c :: next (b :: c :: xs)
  | _ => []

private theorem next_cut (r : Int → Bool) (n t : Nat) (i : Int) :
    next (cut (whole r t) i (n+2)) = cut (whole r (t+1)) (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change _ :: next (cut (whole r t) (i+1) (n+2)) = _ :: _
    have head : rule (whole r t i) (whole r t (i+1)) (whole r t ((i+1)+1)) =
        whole r (t+1) (i+1) := by
      rw [whole, show i+1-1=i by omega]
    exact congr (congrArg List.cons head) (ih (i+1))

private def eval (xs : List Bool) : Nat → Bool
  | 0 => xs.headD false
  | n+1 => eval (next xs) n

private theorem eval_cut (r : Int → Bool) (n t : Nat) (i : Int) :
    eval (cut (whole r t) i (2*n+1)) n = whole r (t+n) (i+n) := by
  induction n generalizing t i with
  | zero => simp [eval, cut]
  | succ n ih =>
    have sz : 2*(n+1)+1 = (2*n+1)+2 := by omega
    rw [eval, sz, next_cut, ih]
    congr 1 <;> omega

def reading (r : Int → Bool) (t : Nat) : Bool := eval (cut r (-(t:Int)) (2*t+1)) t

theorem reading_eq (r : Int → Bool) (t : Nat) : reading r t = whole r t 0 := by
  have e : -(t:Int)+(t:Int)=0 := by omega
  simpa only [reading, whole, Nat.zero_add, e] using eval_cut r t 0 (-(t:Int))


#print axioms reading_eq
#print axioms ether_rule
#print axioms prefix_equivalence
#print axioms translated
end W51.Rule30Line
