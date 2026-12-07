import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Data.Array.Lemmas

namespace W117MaskRUP

structure Row where
  pos : Nat
  neg : Nat
deriving Repr, DecidableEq

def AllBits (f : Nat → Bool) (m : Nat) (b : Bool) : Prop :=
  ∀ i, m.testBit i = true → f i = b

def Falsified (f : Nat → Bool) (r : Row) : Prop :=
  AllBits f r.pos false ∧ AllBits f r.neg true

def Models (f : Nat → Bool) (r : Row) : Prop := ¬ Falsified f r

def includeMask (x y : Nat) : Bool := (x &&& y) == x

theorem included {x y : Nat} (h : includeMask x y = true) {i : Nat}
    (hi : x.testBit i = true) : y.testBit i = true := by
  have eq : x &&& y = x := beq_iff_eq.mp h
  have e := congrArg (fun n : Nat => n.testBit i) eq
  simpa [Nat.testBit_and, hi] using e

theorem all_add_iff (f : Nat → Bool) (m i : Nat) (b : Bool) :
    AllBits f (m ||| 2^i) b ↔ AllBits f m b ∧ f i = b := by
  constructor
  · intro h
    refine ⟨?_, h i (by simp)⟩
    intro j hj
    exact h j (by simp [hj])
  · rintro ⟨h, hi⟩ j hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with hb | hb
    · exact h j hb
    · have e : i = j := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hb)
      simpa [← e] using hi

def subRow (r assigned : Row) : Bool :=
  includeMask r.pos assigned.pos && includeMask r.neg assigned.neg

theorem falsified_of_sub (f : Nat → Bool) (r assigned : Row)
    (h : subRow r assigned = true) (hgood : Falsified f assigned) : Falsified f r := by
  obtain ⟨hp,hn⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨fun i hi => hgood.1 i (included hp hi), fun i hi => hgood.2 i (included hn hi)⟩

def withPos (r : Row) (i : Nat) : Row := ⟨r.pos ||| 2^i,r.neg⟩
def withNeg (r : Row) (i : Nat) : Row := ⟨r.pos,r.neg ||| 2^i⟩

theorem pos_iff (f : Nat → Bool) (r : Row) (i : Nat) :
    Falsified f (withPos r i) ↔ Falsified f r ∧ f i = false := by
  change (AllBits f (r.pos ||| 2^i) false ∧ AllBits f r.neg true) ↔ _
  rw [all_add_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,c⟩,b⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,c⟩,b⟩

theorem neg_iff (f : Nat → Bool) (r : Row) (i : Nat) :
    Falsified f (withNeg r i) ↔ Falsified f r ∧ f i = true := by
  change (AllBits f r.pos false ∧ AllBits f (r.neg ||| 2^i) true) ↔ _
  rw [all_add_iff]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,c⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,c⟩

inductive Hint where
  | pos (row index : Nat)
  | neg (row index : Nat)
  | stop (row : Nat)

def check (db : Array Row) (a : Row) : List Hint → Bool
  | [] => false
  | .stop h :: tail =>
    match db[h]? with
    | none => false
    | some c => tail.isEmpty && subRow c a
  | .pos h i :: tail =>
    match db[h]? with
    | none => false
    | some c => subRow c (withPos a i) && check db (withNeg a i) tail
  | .neg h i :: tail =>
    match db[h]? with
    | none => false
    | some c => subRow c (withNeg a i) && check db (withPos a i) tail

theorem check_sound (f : Nat → Bool) (db : Array Row) (hdb : ∀ c ∈ db, Models f c)
    (target : Row) (hs : List Hint) (valid : check db target hs = true) : Models f target := by
  intro actual
  induction hs generalizing target with
  | nil => simp [check] at valid
  | cons action tail ih =>
    cases action with
    | stop h =>
      cases he : db[h]? with
      | none => simp [check, he] at valid
      | some c =>
        have ok := (Bool.and_eq_true_iff.mp (by simpa only [check,he] using valid)).2
        exact hdb c (Array.mem_of_getElem? he) (falsified_of_sub f c target ok actual)
    | pos h i =>
      cases he : db[h]? with
      | none => simp [check, he] at valid
      | some c =>
        have both : subRow c (withPos target i) = true ∧ check db (withNeg target i) tail = true :=
          Bool.and_eq_true_iff.mp (by simpa only [check,he] using valid)
        cases hv : f i with
        | false =>
          exact hdb c (Array.mem_of_getElem? he) (falsified_of_sub f c _ both.1 ((pos_iff f target i).mpr ⟨actual,hv⟩))
        | true => exact ih (withNeg target i) both.2 ((neg_iff f target i).mpr ⟨actual,hv⟩)
    | neg h i =>
      cases he : db[h]? with
      | none => simp [check, he] at valid
      | some c =>
        have both : subRow c (withNeg target i) = true ∧ check db (withPos target i) tail = true :=
          Bool.and_eq_true_iff.mp (by simpa only [check,he] using valid)
        cases hv : f i with
        | true =>
          exact hdb c (Array.mem_of_getElem? he) (falsified_of_sub f c _ both.1 ((neg_iff f target i).mpr ⟨actual,hv⟩))
        | false => exact ih (withPos target i) both.2 ((pos_iff f target i).mpr ⟨actual,hv⟩)

def pack : List (Nat × Bool) → Row
  | [] => ⟨0,0⟩
  | (i,true) :: ls => withPos (pack ls) i
  | (i,false) :: ls => withNeg (pack ls) i

theorem pack_iff (f : Nat → Bool) (ls : List (Nat × Bool)) :
    Falsified f (pack ls) ↔ ∀ x ∈ ls, f x.1 ≠ x.2 := by
  induction ls with
  | nil => simp [pack, Falsified, AllBits]
  | cons l ls ih =>
    obtain ⟨i,b⟩ := l
    cases b <;> cases hv : f i <;> simp [pack, pos_iff, neg_iff, ih, hv, and_comm]

abbrev Step := Row × List Hint

def additions (db : Array Row) : List Step → Bool
  | [] => true
  | (r,hs) :: next => check db r hs && additions (db.push r) next

theorem additions_sound (f : Nat → Bool) (db : Array Row) (hdb : ∀ c ∈ db, Models f c)
    (steps : List Step) (h : additions db steps = true) : ∀ s ∈ steps, Models f s.1 := by
  induction steps generalizing db with
  | nil => simp
  | cons step tail ih =>
    obtain ⟨r, hs⟩ := step
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp h
    have newgood := check_sound f db hdb r hs hr
    have ext : ∀ c ∈ db.push r, Models f c := by
      intro c hc
      rcases Array.mem_push.mp hc with prev | rfl
      · exact hdb c prev
      · exact newgood
    intro s hs'
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact newgood
    · exact ih (db.push r) ext ht s hs'

end W117MaskRUP
#print axioms W117MaskRUP.check_sound
#print axioms W117MaskRUP.pack_iff
#print axioms W117MaskRUP.additions_sound

