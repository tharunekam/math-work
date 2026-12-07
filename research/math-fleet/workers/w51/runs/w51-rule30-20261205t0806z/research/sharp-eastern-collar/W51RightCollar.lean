import Std

/-! Soundness of a finite right-strip certificate for an alternating Rule 30 wall.
Each state stores a physical 26-cell row, its clock phase and indices for both
possible next exterior bits. The state graph itself is checked in separate pages. -/
namespace W51.RightCollar

abbrev Half := Nat → Nat → Bool
def Driven (u : Half) : Prop :=
  ∀ t j, u (t+1) (j+1) = (u t j != (u t (j+1) || u t (j+2)))

def Wall (u : Half) : Prop := ∀ t, u t 0 = decide (t%2=1)
def lowBit (mode j : Nat) : Bool :=
  if j=5 then true else if j=7 then decide (8≤mode)
  else if j=9 then decide (mode%2=1) else if j=15 then (decide (mode<8) && mode.testBit 1)
  else if j=19 then (decide (mode<8) && mode.testBit 2) else false

def CollarMode (u : Half) (mode : Fin 10) : Prop :=
  ∀ j : Fin 22, u 0 (j.val+1) = lowBit mode.val j.val

def Collar22 (u : Half) : Prop := ∀ j : Fin 22, u 0 (j.val+1) = decide (j.val=5)

structure Table where
  size : Nat
  entry : Nat → Nat

def row (m : Table) (i : Nat) := m.entry i % 67108864
def phase (m : Table) (i : Nat) := (m.entry i / 67108864) % 4
def child (m : Table) (i : Nat) (e : Bool) : Nat :=
  if e then (m.entry i / 2199023255552) % 8192 else (m.entry i / 268435456) % 8192

def updated (s : Nat) (wall outside : Bool) (j : Fin 26) : Bool :=
  let left := if j.val=0 then wall else s.testBit (j.val-1)
  let right := if j.val=25 then outside else s.testBit (j.val+1)
  left != (s.testBit j.val || right)

def Checked (m : Table) (i : Nat) : Prop :=
  (phase m i % 2 = 0 → (row m i).testBit 0 = decide (phase m i = 2)) ∧
  ∀ e : Bool, child m i e < m.size ∧ phase m (child m i e) = (phase m i+1)%4 ∧
    ∀ j : Fin 26, (row m (child m i e)).testBit j.val =
      updated (row m i) (decide (phase m i % 2=1)) e j

instance (m : Table) (i : Nat) : Decidable (Checked m i) := by
  unfold Checked
  infer_instance

def seedIndex (a b c d : Bool) := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def seedBit (mode j : Nat) (a b c d : Bool) :=
  if j<22 then lowBit mode j else if j=22 then a else if j=23 then b else if j=24 then c else d

def start (mode : Fin 10) (a b c d : Bool) := 16*mode.val + seedIndex a b c d

def SeedChecked (m : Table) (mode : Fin 10) : Prop := ∀ a b c d : Bool,
  start mode a b c d < m.size ∧ phase m (start mode a b c d) = 0 ∧
    ∀ j : Fin 26, (row m (start mode a b c d)).testBit j.val = seedBit mode.val j.val a b c d

instance (m : Table) (mode : Fin 10) : Decidable (SeedChecked m mode) := by
  unfold SeedChecked
  infer_instance

def InitialChecked (m : Table) : Prop := ∀ mode : Fin 10, SeedChecked m mode

instance (m : Table) : Decidable (InitialChecked m) := by
  unfold InitialChecked
  infer_instance

private def Fits (u : Half) (t s : Nat) : Prop :=
  ∀ j : Fin 26, u t (j.val+1) = s.testBit j.val

private theorem advance (u : Half) (runs : Driven u) (t s : Nat) (fits : Fits u t s)
    (j : Fin 26) :
    u (t+1) (j.val+1) = updated s (u t 0) (u t 27) j := by
  have left : u t j.val = if j.val=0 then u t 0 else s.testBit (j.val-1) := by
    by_cases atWall : j.val=0
    · simp only [atWall, if_pos]
    · rw [if_neg atWall]
      have h := fits ⟨j.val-1, by omega⟩
      change u t (j.val-1+1) = _ at h
      simpa only [show j.val-1+1=j.val by omega] using h
  have right : u t (j.val+2) = if j.val=25 then u t 27 else s.testBit (j.val+1) := by
    by_cases atEdge : j.val=25
    · simp only [atEdge, if_pos]
    · rw [if_neg atEdge]
      exact fits ⟨j.val+1, by omega⟩
  simpa only [updated, left, right, fits j] using runs t j.val

private theorem initial_fits (u : Half) (mode : Fin 10) (collar : CollarMode u mode) (j : Fin 26) :
    u 0 (j.val+1) = seedBit mode.val j.val (u 0 23) (u 0 24) (u 0 25) (u 0 26) := by
  by_cases small : j.val < 22
  · simpa only [seedBit, if_pos small] using collar ⟨j.val, small⟩
  · have h : j.val=22 ∨ j.val=23 ∨ j.val=24 ∨ j.val=25 := by omega
    rcases h with h | h | h | h <;> simp [h, seedBit]

private theorem present (m : Table) (init : InitialChecked m)
    (all : ∀ i, i < m.size → Checked m i) (u : Half) (run : Driven u)
    (clock : Wall u) (mode : Fin 10) (collar : CollarMode u mode) (t : Nat) :
    ∃ i < m.size, phase m i = t%4 ∧ Fits u t (row m i) := by
  induction t with
  | zero =>
    let a := u 0 23
    let b := u 0 24
    let c := u 0 25
    let d := u 0 26
    obtain ⟨bound, ph, bits⟩ := init mode a b c d
    refine ⟨start mode a b c d, bound, ph, ?_⟩
    intro j
    exact (initial_fits u mode collar j).trans (bits j).symm
  | succ t ih =>
    obtain ⟨i, hi, ph, fits⟩ := ih
    let e := u t 27
    obtain ⟨bound, nextPhase, bits⟩ := (all i hi).2 e
    refine ⟨child m i e, bound, ?_, ?_⟩
    · rw [nextPhase, ph]
      omega
    · intro j
      rw [bits j]
      have wall : u t 0 = decide (phase m i % 2=1) := by
        rw [clock, ph, show t%4%2=t%2 by omega]
      simpa only [wall] using advance u run t (row m i) fits j

/-- All completions of an admissible mode on the first 22 cells have the same adjacent bit
at every white time, provided the finite transition table passes. -/
theorem white_right_of_table (m : Table) (init : InitialChecked m)
    (all : ∀ i, i < m.size → Checked m i) (u : Half) (run : Driven u)
    (clock : Wall u) (mode : Fin 10) (collar : CollarMode u mode) (t : Nat) (white : t%2=0) :
    u t 1 = decide (t%4=2) := by
  obtain ⟨i, hi, ph, fits⟩ := present m init all u run clock mode collar t
  have bit := (all i hi).1 (by omega : phase m i % 2=0)
  rw [ph] at bit
  exact (fits ⟨0, by decide⟩).trans bit

#print axioms white_right_of_table
end W51.RightCollar
