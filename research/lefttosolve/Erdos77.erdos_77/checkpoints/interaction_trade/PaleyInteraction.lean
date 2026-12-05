import Init

namespace Erdos77PaleyInteraction

set_option maxHeartbeats 3000000

/- Pair selections are nonnegative integer multiplicities. Indicator vectors of
interface hitting sets are the 0/1 special case. The theorem for each orientation
says every feasible selection of cost at most the displayed minimum equals the
given witness. Only inclusion-minimal required clauses enter its arithmetic proof. -/

def rowCost (u v f g : Nat) : Nat := u + v + f * g

/- Bit positions, in order, correspond to pair IDs 2, 4, 5, 10, 24, 26, 27, 32, 112, 114, 115, 120. -/
def rawCost (x : Fin 12 → Nat) : Nat :=
  rowCost 1 1 2 23 * x 0 +
  rowCost 1 1 2 7 * x 1 +
  rowCost 1 8 2 1 * x 2 +
  rowCost 1 46 2 1 * x 3 +
  rowCost 1 1 4 23 * x 4 +
  rowCost 1 1 4 7 * x 5 +
  rowCost 1 8 4 1 * x 6 +
  rowCost 1 46 4 1 * x 7 +
  rowCost 23 1 1 23 * x 8 +
  rowCost 23 1 1 7 * x 9 +
  rowCost 23 8 1 1 * x 10 +
  rowCost 23 46 1 1 * x 11

def raw0Hits (x : Fin 12 → Nat) : Prop :=
  (x 0 > 0 ∨ x 2 > 0 ∨ x 3 > 0) ∧
  (x 0 > 0 ∨ x 3 > 0) ∧
  (x 4 > 0 ∨ x 6 > 0 ∨ x 7 > 0) ∧
  (x 4 > 0 ∨ x 6 > 0 ∨ x 8 > 0 ∨ x 10 > 0) ∧
  (x 4 > 0 ∨ x 7 > 0) ∧
  (x 4 > 0 ∨ x 7 > 0 ∨ x 8 > 0 ∨ x 11 > 0) ∧
  (x 5 > 0 ∨ x 7 > 0 ∨ x 9 > 0 ∨ x 11 > 0) ∧
  (x 5 > 0 ∨ x 9 > 0) ∧
  (x 6 > 0 ∨ x 7 > 0 ∨ x 10 > 0 ∨ x 11 > 0) ∧
  (x 6 > 0 ∨ x 10 > 0) ∧
  (x 8 > 0 ∨ x 10 > 0) ∧
  (x 8 > 0 ∨ x 10 > 0 ∨ x 11 > 0)

def raw0Avoids (x : Fin 12 → Nat) : Prop :=
  (x 0 = 0 ∨ x 1 = 0 ∨ x 4 = 0 ∨ x 5 = 0) ∧
  (x 0 = 0 ∨ x 1 = 0 ∨ x 8 = 0 ∨ x 9 = 0) ∧
  (x 0 = 0 ∨ x 4 = 0) ∧
  (x 0 = 0 ∨ x 8 = 0) ∧
  (x 1 = 0 ∨ x 2 = 0 ∨ x 5 = 0 ∨ x 6 = 0) ∧
  (x 1 = 0 ∨ x 2 = 0 ∨ x 9 = 0 ∨ x 10 = 0) ∧
  (x 1 = 0 ∨ x 5 = 0) ∧
  (x 3 = 0 ∨ x 7 = 0) ∧
  (x 4 = 0) ∧
  (x 4 = 0 ∨ x 5 = 0) ∧
  (x 5 = 0 ∨ x 6 = 0) ∧
  (x 9 = 0 ∨ x 10 = 0)

def raw0Witness (i : Fin 12) : Nat :=
  if i.val = 0 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 10 then 1 else 0

theorem raw0_minimum :
    raw0Hits raw0Witness ∧ raw0Avoids raw0Witness ∧
    rawCost raw0Witness = 161 ∧
    ∀ x, raw0Hits x → rawCost x ≤ 161 → x = raw0Witness := by
  refine ⟨by unfold raw0Hits; decide +kernel, by unfold raw0Avoids; decide +kernel, by decide +kernel, ?_⟩
  intro x hit budget
  change 48 * x 0 + 16 * x 1 + 11 * x 2 + 49 * x 3 + 94 * x 4 + 30 * x 5 + 13 * x 6 + 51 * x 7 + 47 * x 8 + 31 * x 9 + 32 * x 10 + 70 * x 11 ≤ 161 at budget
  have coordinates : x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 1 ∧ x 6 = 0 ∧ x 7 = 1 ∧ x 8 = 0 ∧ x 9 = 0 ∧ x 10 = 1 ∧ x 11 = 0 := by
    obtain ⟨_, h1, _, _, h4, _, _, h7, _, h9, h10, _⟩ := hit
    rcases h1 with h1 | h1 <;>
      rcases h4 with h4 | h4 <;>
      rcases h7 with h7 | h7 <;>
      rcases h9 with h9 | h9 <;>
      rcases h10 with h10 | h10 <;>
      first | exfalso; omega | repeat' constructor <;> omega
  funext i
  obtain ⟨j, hj⟩ := i
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := coordinates
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11

#print axioms raw0_minimum

def raw1Hits (x : Fin 12 → Nat) : Prop :=
  (x 0 > 0 ∨ x 1 > 0 ∨ x 4 > 0 ∨ x 5 > 0) ∧
  (x 0 > 0 ∨ x 1 > 0 ∨ x 8 > 0 ∨ x 9 > 0) ∧
  (x 0 > 0 ∨ x 4 > 0) ∧
  (x 0 > 0 ∨ x 8 > 0) ∧
  (x 1 > 0 ∨ x 2 > 0 ∨ x 5 > 0 ∨ x 6 > 0) ∧
  (x 1 > 0 ∨ x 2 > 0 ∨ x 9 > 0 ∨ x 10 > 0) ∧
  (x 1 > 0 ∨ x 5 > 0) ∧
  (x 3 > 0 ∨ x 7 > 0) ∧
  (x 4 > 0) ∧
  (x 4 > 0 ∨ x 5 > 0) ∧
  (x 5 > 0 ∨ x 6 > 0) ∧
  (x 9 > 0 ∨ x 10 > 0)

def raw1Avoids (x : Fin 12 → Nat) : Prop :=
  (x 0 = 0 ∨ x 2 = 0 ∨ x 3 = 0) ∧
  (x 0 = 0 ∨ x 3 = 0) ∧
  (x 4 = 0 ∨ x 6 = 0 ∨ x 7 = 0) ∧
  (x 4 = 0 ∨ x 6 = 0 ∨ x 8 = 0 ∨ x 10 = 0) ∧
  (x 4 = 0 ∨ x 7 = 0) ∧
  (x 4 = 0 ∨ x 7 = 0 ∨ x 8 = 0 ∨ x 11 = 0) ∧
  (x 5 = 0 ∨ x 7 = 0 ∨ x 9 = 0 ∨ x 11 = 0) ∧
  (x 5 = 0 ∨ x 9 = 0) ∧
  (x 6 = 0 ∨ x 7 = 0 ∨ x 10 = 0 ∨ x 11 = 0) ∧
  (x 6 = 0 ∨ x 10 = 0) ∧
  (x 8 = 0 ∨ x 10 = 0) ∧
  (x 8 = 0 ∨ x 10 = 0 ∨ x 11 = 0)

def raw1Witness (i : Fin 12) : Nat :=
  if i.val = 1 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 9 then 1 else 0

theorem raw1_minimum :
    raw1Hits raw1Witness ∧ raw1Avoids raw1Witness ∧
    rawCost raw1Witness = 250 ∧
    ∀ x, raw1Hits x → rawCost x ≤ 250 → x = raw1Witness := by
  refine ⟨by unfold raw1Hits; decide +kernel, by unfold raw1Avoids; decide +kernel, by decide +kernel, ?_⟩
  intro x hit budget
  change 48 * x 0 + 16 * x 1 + 11 * x 2 + 49 * x 3 + 94 * x 4 + 30 * x 5 + 13 * x 6 + 51 * x 7 + 47 * x 8 + 31 * x 9 + 32 * x 10 + 70 * x 11 ≤ 250 at budget
  have coordinates : x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 0 ∧ x 6 = 1 ∧ x 7 = 0 ∧ x 8 = 1 ∧ x 9 = 1 ∧ x 10 = 0 ∧ x 11 = 0 := by
    obtain ⟨_, _, _, h3, _, _, h6, h7, h8, _, h10, h11⟩ := hit
    rcases h3 with h3 | h3 <;>
      rcases h6 with h6 | h6 <;>
      rcases h7 with h7 | h7 <;>
      rcases h10 with h10 | h10 <;>
      rcases h11 with h11 | h11 <;>
      first | exfalso; omega | repeat' constructor <;> omega
  funext i
  obtain ⟨j, hj⟩ := i
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := coordinates
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11

#print axioms raw1_minimum

/- Bit positions, in order, correspond to pair IDs 2, 10, 24, 26, 27, 32, 112, 114, 115. -/
def coreCost (x : Fin 9 → Nat) : Nat :=
  rowCost 1 1 2 23 * x 0 +
  rowCost 1 46 2 1 * x 1 +
  rowCost 1 1 4 23 * x 2 +
  rowCost 1 1 4 7 * x 3 +
  rowCost 1 8 4 1 * x 4 +
  rowCost 1 46 4 1 * x 5 +
  rowCost 23 1 1 23 * x 6 +
  rowCost 23 1 1 7 * x 7 +
  rowCost 23 8 1 1 * x 8

def core0Hits (x : Fin 9 → Nat) : Prop :=
  (x 0 > 0 ∨ x 1 > 0) ∧
  (x 2 > 0 ∨ x 5 > 0) ∧
  (x 3 > 0 ∨ x 7 > 0) ∧
  (x 4 > 0 ∨ x 8 > 0) ∧
  (x 6 > 0 ∨ x 8 > 0)

def core0Avoids (x : Fin 9 → Nat) : Prop :=
  (x 0 = 0 ∨ x 6 = 0) ∧
  (x 1 = 0 ∨ x 5 = 0) ∧
  (x 2 = 0) ∧
  (x 3 = 0 ∨ x 4 = 0) ∧
  (x 7 = 0 ∨ x 8 = 0)

def core0Witness (i : Fin 9) : Nat :=
  if i.val = 0 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 8 then 1 else 0

theorem core0_minimum :
    core0Hits core0Witness ∧ core0Avoids core0Witness ∧
    coreCost core0Witness = 161 ∧
    ∀ x, core0Hits x → coreCost x ≤ 161 → x = core0Witness := by
  refine ⟨by unfold core0Hits; decide +kernel, by unfold core0Avoids; decide +kernel, by decide +kernel, ?_⟩
  intro x hit budget
  change 48 * x 0 + 49 * x 1 + 94 * x 2 + 30 * x 3 + 13 * x 4 + 51 * x 5 + 47 * x 6 + 31 * x 7 + 32 * x 8 ≤ 161 at budget
  have coordinates : x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 1 ∧ x 4 = 0 ∧ x 5 = 1 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 1 := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hit
    rcases h0 with h0 | h0 <;>
      rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;>
      first | exfalso; omega | repeat' constructor <;> omega
  funext i
  obtain ⟨j, hj⟩ := i
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := coordinates
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8

#print axioms core0_minimum

def core1Hits (x : Fin 9 → Nat) : Prop :=
  (x 0 > 0 ∨ x 6 > 0) ∧
  (x 1 > 0 ∨ x 5 > 0) ∧
  (x 2 > 0) ∧
  (x 3 > 0 ∨ x 4 > 0) ∧
  (x 7 > 0 ∨ x 8 > 0)

def core1Avoids (x : Fin 9 → Nat) : Prop :=
  (x 0 = 0 ∨ x 1 = 0) ∧
  (x 2 = 0 ∨ x 5 = 0) ∧
  (x 3 = 0 ∨ x 7 = 0) ∧
  (x 4 = 0 ∨ x 8 = 0) ∧
  (x 6 = 0 ∨ x 8 = 0)

def core1Witness (i : Fin 9) : Nat :=
  if i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 7 then 1 else 0

theorem core1_minimum :
    core1Hits core1Witness ∧ core1Avoids core1Witness ∧
    coreCost core1Witness = 234 ∧
    ∀ x, core1Hits x → coreCost x ≤ 234 → x = core1Witness := by
  refine ⟨by unfold core1Hits; decide +kernel, by unfold core1Avoids; decide +kernel, by decide +kernel, ?_⟩
  intro x hit budget
  change 48 * x 0 + 49 * x 1 + 94 * x 2 + 30 * x 3 + 13 * x 4 + 51 * x 5 + 47 * x 6 + 31 * x 7 + 32 * x 8 ≤ 234 at budget
  have coordinates : x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 0 ∧ x 4 = 1 ∧ x 5 = 0 ∧ x 6 = 1 ∧ x 7 = 1 ∧ x 8 = 0 := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hit
    rcases h0 with h0 | h0 <;>
      rcases h1 with h1 | h1 <;>
      rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;>
      first | exfalso; omega | repeat' constructor <;> omega
  funext i
  obtain ⟨j, hj⟩ := i
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := coordinates
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8

#print axioms core1_minimum

end Erdos77PaleyInteraction
