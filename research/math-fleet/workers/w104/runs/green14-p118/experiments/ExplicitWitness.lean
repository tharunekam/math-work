prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.Fin.Lemmas
import Init.RCases
import Init.Omega

namespace Green14Direct

def NoRedTriples (c : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a + 2*d < 218 → ¬ (c a = true ∧ c (a+d) = true ∧ c (a+2*d) = true)

def NoBlueRuns (c : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a + 14*d < 218 → ∃ i : Fin 15, c (a+i.val*d)=true

def agrees (c : Nat → Bool) (pins : List (Fin 218 × Bool)) : Prop :=
  ∀ pc ∈ pins, c pc.1.val = pc.2

def SolvedPins (pins : List (Fin 218 × Bool)) : Prop :=
  ∀ c, NoRedTriples c → NoBlueRuns c → agrees c pins → False

structure BoardRow where
  start : Nat
  distance : Nat
  positive : 0 < distance
  inside : start+14*distance<218

def boardRow (a d : Nat) : BoardRow :=
  if h : 0 < d ∧ a + 14*d < 218 then ⟨a,d,h.1,h.2⟩
  else ⟨0,1,by decide,by decide⟩

structure RawMarks where
  red : Nat
  blue : Nat

def RawMarks.Valid (s : RawMarks) (c : Nat → Bool) : Prop :=
  (∀ x, s.red.testBit x = true → c x = true) ∧
  (∀ x, s.blue.testBit x = true → c x = false)

def addRaw (s : RawMarks) (p : Nat) : Bool → RawMarks
  | true => ⟨s.red ||| (1 <<< p),s.blue⟩
  | false => ⟨s.red,s.blue ||| (1 <<< p)⟩

private theorem logBit (p q : Nat) (h : (1 <<< p : Nat).testBit q = true) : p=q := by
  simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] using h

theorem addRaw_valid {c : Nat → Bool} {s : RawMarks} (good : s.Valid c)
    (p : Nat) (v : Bool) (color : c p = v) : (addRaw s p v).Valid c := by
  cases v with
  | false =>
    refine ⟨good.1,?_⟩
    intro q hit
    change (s.blue ||| (1 <<< p)).testBit q = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with old | fresh
    · exact good.2 q old
    · simpa [← logBit p q fresh] using color
  | true =>
    refine ⟨?_,good.2⟩
    intro q hit
    change (s.red ||| (1 <<< p)).testBit q = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with old | fresh
    · exact good.1 q old
    · simpa [← logBit p q fresh] using color

def rawPins : List (Fin 218 × Bool) → RawMarks
  | [] => ⟨0,0⟩
  | (p,v)::xs => addRaw (rawPins xs) p.val v

theorem rawPins_valid {c : Nat → Bool} (pins : List (Fin 218 × Bool))
    (good : agrees c pins) : (rawPins pins).Valid c := by
  induction pins with
  | nil => constructor <;> intro q h <;> simp [rawPins] at h
  | cons pv xs ih =>
    rcases pv with ⟨p,v⟩
    apply addRaw_valid (ih (fun pc h => good pc (List.mem_cons_of_mem _ h)))
    exact good (p,v) (by simp)

def apBlue (s : RawMarks) (q a d : Nat) : Bool :=
  decide (0 < d ∧ a+2*d<218) &&
    ((((q==a) && (s.red.testBit (a+d) && s.red.testBit (a+2*d))) ||
     ((q==a+d) && (s.red.testBit a && s.red.testBit (a+2*d)))) ||
     ((q==a+2*d) && (s.red.testBit a && s.red.testBit (a+d))))

theorem apBlue_sound {c : Nat → Bool} (nr : NoRedTriples c) {s : RawMarks}
    (good : s.Valid c) (q a d : Nat) (h : apBlue s q a d = true) : c q = false := by
  simp only [apBlue,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨positive,inside⟩,hit⟩ := h
  cases e : c q with
  | false => rfl
  | true =>
    apply False.elim
    apply nr a d positive inside
    rcases hit with (⟨eq,one,two⟩ | ⟨eq,one,two⟩) | ⟨eq,one,two⟩
    · exact ⟨eq ▸ e,good.1 _ one,good.1 _ two⟩
    · exact ⟨good.1 _ one,eq ▸ e,good.1 _ two⟩
    · exact ⟨good.1 _ one,good.1 _ two,eq ▸ e⟩

def cell (s : RawMarks) (q hint : Nat) : Bool :=
  s.blue.testBit q || apBlue s q (hint % 256) (hint / 256)

def rowMarked (s : RawMarks) (row : BoardRow) (skip : Option Nat) (hints : Nat) : Bool :=
  (List.range 15).all fun i =>
    let p := row.start+i*row.distance
    (some p == skip) || cell s p ((hints >>> (16*i)) % 65536)

private theorem markedRed {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    {s : RawMarks} (good : s.Valid c) (row : BoardRow) (skip : Option Nat) (hints : Nat)
    (closed : rowMarked s row skip hints = true) : ∃ p, skip=some p ∧ c p=true := by
  obtain ⟨i,red⟩ := nb row.start row.distance row.positive row.inside
  have flag := List.all_eq_true.mp closed i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true,beq_iff_eq,cell] at flag
  rcases flag with same | explicit | triangle
  · exact ⟨_,same.symm,red⟩
  · rw [good.2 _ explicit] at red
    contradiction
  · rw [apBlue_sound nr good _ _ _ triangle] at red
    contradiction

inductive WitnessTrace
  | conflict (row : BoardRow) (hints : Nat)
  | singleton (row : BoardRow) (point hints : Nat) (next : WitnessTrace)
  | branch (point : Nat) (yes no : WitnessTrace)

def WitnessTrace.check : WitnessTrace → RawMarks → Bool
  | .conflict row hints, s => rowMarked s row none hints
  | .singleton row p hints next, s => rowMarked s row (some p) hints && next.check (addRaw s p true)
  | .branch p yes no, s => yes.check (addRaw s p true) && no.check (addRaw s p false)

theorem WitnessTrace.sound {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (trace : WitnessTrace) (s : RawMarks) (good : s.Valid c) (closed : trace.check s = true) : False := by
  induction trace generalizing s with
  | conflict row hints =>
    obtain ⟨_,impossible,_⟩ := markedRed nr nb good row none hints closed
    contradiction
  | singleton row p hints next ih =>
    rw [WitnessTrace.check,Bool.and_eq_true] at closed
    obtain ⟨x,eq,red⟩ := markedRed nr nb good row (some p) hints closed.1
    have same := Option.some.inj eq
    exact ih _ (addRaw_valid good p true (same ▸ red)) closed.2
  | branch p yes no yi ni =>
    rw [WitnessTrace.check,Bool.and_eq_true] at closed
    cases eq : c p with
    | true => exact yi _ (addRaw_valid good p true eq) closed.1
    | false => exact ni _ (addRaw_valid good p false eq) closed.2

theorem witness_solves (pins : List (Fin 218 × Bool)) (trace : WitnessTrace)
    (proof : trace.check (rawPins pins) = true) : SolvedPins pins := by
  intro c nr nb good
  exact trace.sound nr nb _ (rawPins_valid pins good) proof

#print axioms witness_solves
end Green14Direct
