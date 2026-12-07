import Init

namespace NativeThirtyAndThirtyOne

/-- Canonical signed families are encoded as 2187 * direction + line total. -/
def Holds (D : Nat → Nat) (key : Nat) : Prop :=
  D (key / 2187) = key % 2187

/-- A target sign forces a row of the obligatory mark that carries it.
The signed entries of that row hold together. -/
def Covered (D : Nat → Nat) (targets : List Nat) (rows : List (List Nat)) : Prop :=
  ∀ i : Fin targets.length, Holds D targets[i] →
    ∃ j : Fin rows.length, targets[i] ∈ rows[j] ∧
      ∀ key, key ∈ rows[j] → Holds D key

def targets30 : List Nat := [79987,80513,899749,900398]

def rows30 : List (List Nat) :=
  [[],
   [2108268],
   [2396952],
   [2108268,2396952],
   [79987,2108268,2396952],
   [80513,2108268,2396952],
   [899749,2108268,2396952],
   [900398,2108268,2396952]]

theorem mark30_projection :
    ∀ i : Fin targets30.length, ∀ j : Fin rows30.length,
      targets30[i] ∈ rows30[j] →
        2108268 ∈ rows30[j] ∧ 2396952 ∈ rows30[j] := by
  decide

def targets31 : List Nat := [312415,683151,1878997,1879361]

def rows31 : List (List Nat) :=
  [[],
   [1992357],
   [909792],
   [312415,909792,1992357],
   [683151,909792,1992357],
   [909792,1878997,1992357],
   [909792,1879361,1992357]]

theorem mark31_projection :
    ∀ i : Fin targets31.length, ∀ j : Fin rows31.length,
      targets31[i] ∈ rows31[j] →
        909792 ∈ rows31[j] ∧ 1992357 ∈ rows31[j] := by
  decide

/-- Transfer a physically incompatible pair through an exhaustive projected catalogue. -/
theorem transfer (D : Nat → Nat) (targets : List Nat) (rows : List (List Nat))
    (left right : Nat) (covered : Covered D targets rows)
    (projection : ∀ i : Fin targets.length, ∀ j : Fin rows.length,
      targets[i] ∈ rows[j] → left ∈ rows[j] ∧ right ∈ rows[j])
    (incompatible : ¬ (Holds D left ∧ Holds D right)) :
    ∀ i : Fin targets.length, ¬ Holds D targets[i] := by
  intro i present
  obtain ⟨j, carried, realized⟩ := covered i present
  have pair := projection i j carried
  exact incompatible ⟨realized left pair.1, realized right pair.2⟩

/-- All eight signed exclusions on the common 59,490-row baseline.
Coverage by the original native marks and the two marked-incidence conflicts
are explicit hypotheses. The original row IDs for each distinct projected
row are recorded with the independent finite certificate. -/
theorem eight_signed_exclusions (D : Nat → Nat)
    (c30 : Covered D targets30 rows30) (c31 : Covered D targets31 rows31)
    (physical30 : ¬ (Holds D 2108268 ∧ Holds D 2396952))
    (physical31 : ¬ (Holds D 909792 ∧ Holds D 1992357)) :
    D 36 ≠ 1255 ∧
    D 36 ≠ 1781 ∧
    D 411 ≠ 892 ∧
    D 411 ≠ 1541 ∧
    D 142 ≠ 1861 ∧
    D 312 ≠ 807 ∧
    D 859 ≠ 364 ∧
    D 859 ≠ 728 := by
  have h30 := transfer D targets30 rows30 2108268 2396952
    c30 mark30_projection physical30
  have h31 := transfer D targets31 rows31 909792 1992357
    c31 mark31_projection physical31
  have q30 (i : Fin targets30.length) (k : Nat) (value : targets30[i] = k) : ¬ Holds D k := by
    rw [← value]
    exact h30 i
  have q31 (i : Fin targets31.length) (k : Nat) (value : targets31[i] = k) : ¬ Holds D k := by
    rw [← value]
    exact h31 i
  exact ⟨by simpa [Holds] using (q30 ⟨0, by decide⟩ 79987 (by decide)),
    by simpa [Holds] using (q30 ⟨1, by decide⟩ 80513 (by decide)),
    by simpa [Holds] using (q30 ⟨2, by decide⟩ 899749 (by decide)),
    by simpa [Holds] using (q30 ⟨3, by decide⟩ 900398 (by decide)),
    by simpa [Holds] using (q31 ⟨0, by decide⟩ 312415 (by decide)),
    by simpa [Holds] using (q31 ⟨1, by decide⟩ 683151 (by decide)),
    by simpa [Holds] using (q31 ⟨2, by decide⟩ 1878997 (by decide)),
    by simpa [Holds] using (q31 ⟨3, by decide⟩ 1879361 (by decide))⟩

end NativeThirtyAndThirtyOne

#print axioms NativeThirtyAndThirtyOne.mark30_projection
#print axioms NativeThirtyAndThirtyOne.mark31_projection
#print axioms NativeThirtyAndThirtyOne.transfer
#print axioms NativeThirtyAndThirtyOne.eight_signed_exclusions
