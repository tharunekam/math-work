import PhysicalTree

namespace Erdos142Interval90.UnitCover.LayeredPacking
open FourTermInterval

/-- Binary addition of a row mask to the pointwise row multiplicities. -/
def addMask (m : Nat) : List Nat → List Nat
  | [] => if m = 0 then [] else [m]
  | p :: rest => if m = 0 then p :: rest else (p ^^^ m) :: addMask (p &&& m) rest

def planes : List Cell → List Nat
  | [] => []
  | row :: rest => addMask row.bits (planes rest)

def planeCredit (yes : Nat) : List Nat → Nat
  | [] => 0
  | p :: rest => fastPopulation (p &&& yes) + 2 * planeCredit yes rest

private theorem count_carry (xs : List Nat) (p m yes : Nat) :
    xs.countP (((p ^^^ m) &&& yes).testBit) + 2 * xs.countP (((p &&& m) &&& yes).testBit) =
      xs.countP ((p &&& yes).testBit) + xs.countP ((m &&& yes).testBit) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.countP_cons]
    cases hp : p.testBit i <;> cases hm : m.testBit i <;> cases hy : yes.testBit i <;>
      simp [Nat.testBit_and, Nat.testBit_xor, hp, hm, hy] <;> omega

private theorem population_carry (p m yes : Nat) :
    fastPopulation ((p ^^^ m) &&& yes) + 2 * fastPopulation ((p &&& m) &&& yes) =
      fastPopulation (p &&& yes) + fastPopulation (m &&& yes) := by
  simpa only [fastPopulation_eq, pop] using count_carry domain p m yes

private theorem zero_population : fastPopulation 0 = 0 := by decide +kernel

theorem add_credit (yes m : Nat) (ps : List Nat) :
    planeCredit yes (addMask m ps) = fastPopulation (m &&& yes) + planeCredit yes ps := by
  induction ps generalizing m with
  | nil =>
    by_cases h : m = 0 <;> simp [addMask, planeCredit, h, zero_population]
  | cons p rest ih =>
    by_cases h : m = 0
    · simp [addMask, h, zero_population]
    · simp only [addMask, h, if_false, planeCredit, ih]
      have carry := population_carry p m yes
      omega

theorem planes_credit (rs : List Cell) (yes : Nat) :
    planeCredit yes (planes rs) = credit rs yes := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change planeCredit yes (addMask r.bits (planes rs)) =
      pop (r.bits &&& yes) + credit rs yes
    rw [add_credit, ih, fastPopulation_eq]

/-- Each field used by a ground decision is linked to the original physical rows. -/
structure Packing where
  rows : List Cell
  shape : Nat
  charge : Nat
  layers : List Nat
  correct : unions rows = shape ∧ caps rows = charge ∧ planes rows = layers

def Packing.valid (p : Packing) (b yes no : Nat) : Bool :=
  decide (fastPopulation yes + fastPopulation ((2^90-1) ^^^ (p.shape ||| (yes ||| no))) +
    p.charge ≤ b + planeCredit yes p.layers)

theorem Packing.sound (p : Packing) {b yes no : Nat} (good : p.valid b yes no = true) :
    Upper yes no b := by
  apply leaf p.rows
  have bound : fastPopulation yes + fastPopulation ((2^90-1) ^^^ (p.shape ||| (yes ||| no))) +
      p.charge ≤ b + planeCredit yes p.layers := of_decide_eq_true good
  simpa only [outside, ← p.correct.1, ← p.correct.2.1, ← p.correct.2.2,
    planes_credit, fastPopulation_eq] using bound

inductive Tree where
  | conflict (row : Cell)
  | packing (certificate : Packing)
  | split (i : Nat) (selected rejected : Tree)

def Tree.valid : Tree → Nat → Nat → Bool
  | .conflict row, yes, _ => decide (row.cap < fastPopulation (row.bits &&& yes))
  | .packing certificate, yes, no => certificate.valid 40 yes no
  | .split i selected rejected, yes, no =>
    selected.valid (yes ||| 2^i) no && rejected.valid yes (no ||| 2^i)

theorem Tree.sound (t : Tree) (yes no : Nat) (verified : t.valid yes no = true) :
    Upper yes no 40 := by
  induction t generalizing yes no with
  | conflict row =>
    apply impossible row
    simpa only [Tree.valid, decide_eq_true_eq, fastPopulation_eq] using verified
  | packing cert => exact cert.sound verified
  | split i a b left right =>
    have parts := Bool.and_eq_true_iff.mp verified
    exact UnitCover.split (left _ _ parts.1) (right _ _ parts.2)

def checks (rows : List (Nat × Tree)) : Bool :=
  rows.all fun pair => pair.2.valid (initial pair.1) (absent pair.1)

theorem family {rows : List (Nat × Tree)} (accepted : checks rows = true) :
    BoundFor (rows.map Prod.fst) := by
  intro s free member
  obtain ⟨⟨word,tree⟩, occurs, origin⟩ := List.mem_map.mp member
  exact prefix_case (tree.sound _ _ (List.all_eq_true.mp accepted (word,tree) occurs)) free origin.symm

end Erdos142Interval90.UnitCover.LayeredPacking
