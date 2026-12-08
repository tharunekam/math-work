module

public import HostCubicBase
import all CubicCycleBoundary

public section

namespace Erdos552.HostCubic

open CubicCycleBoundary
variable {V : Type} {E : V → V → Prop} {core : Fin 4 → V}

/-- The six boundary labels are derived from the cubic neighborhood of the
four-cycle. The first two labels are common neighbors of opposite vertices. -/
structure CubicFrame (E : V → V → Prop) (core : Fin 4 → V) where
  boundary : Fin 6 → V
  injective : Injective boundary
  outside : ∀ b i, boundary b ≠ core i
  neighbors : ∀ i x, E (core i) x ↔ x = core (mate i) ∨
    x = boundary (hub i) ∨ x = boundary (single i)

private def side (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
private def first (p : Fin 2) : Fin 4 := ⟨p.val, by omega⟩
private def second (p : Fin 2) : Fin 4 := ⟨p.val + 2, by omega⟩
private def other (i : Fin 4) : Fin 4 := ⟨(i.val+2)%4, Nat.mod_lt _ (by decide)⟩

private theorem pair_members : ∀ (p : Fin 2) (i : Fin 4),
    side i = p ↔ i = first p ∨ i = second p := by decide
private theorem pair_facts : ∀ p : Fin 2, first p ≠ second p ∧
    side (first p) = p ∧ side (second p) = p := by decide
private theorem other_facts : ∀ i : Fin 4, other i ≠ i ∧ side (other i) = side i ∧
    (∀ j, side j = side i → j ≠ i → j = other i) := by decide
private theorem mates_injective : ∀ i j : Fin 4, mate i = mate j → i = j := by decide

private theorem same_side_of_neighbor (hc : Injective core) (hl : wholeLeave E core)
    {i j : Fin 4} {x : V} (hi : E (core i) x) (hj : E (core j) x) : side i = side j := by
  by_cases h : side i = side j
  · exact h
  · have diff : core i ≠ core j := fun e => h (congrArg side (hc e))
    have no := (hl i (core j) diff).mpr ⟨j, rfl, fun eq => h (Fin.ext eq)⟩
    exact False.elim (no ⟨x, hi, hj⟩)

private theorem hub_exists (hc : Injective core) (hl : wholeLeave E core) (p : Fin 2) :
    ∃ x, E (core (first p)) x ∧ E (core (second p)) x := by
  apply Classical.byContradiction
  intro h
  have diff : core (first p) ≠ core (second p) := fun e => (pair_facts p).1 (hc e)
  obtain ⟨j, eq, diffSide⟩ := (hl (first p) (core (second p)) diff).mp h
  have ej := hc eq
  have es : side (first p) = side j := (pair_facts p).2.1.trans ((pair_facts p).2.2.symm.trans (congrArg side ej))
  exact diffSide (congrArg Fin.val es)

private theorem third_neighbor {v a b : V} (d : degreeThree E v)
    (ha : E v a) (hb : E v b) (hab : a ≠ b) :
    ∃ s, s ≠ a ∧ s ≠ b ∧ ∀ x, E v x ↔ x = a ∨ x = b ∨ x = s := by
  obtain ⟨i, j, k, hij, hik, hjk, spec⟩ := d
  have pick : ∃ s, s ≠ a ∧ s ≠ b ∧ (s = i ∨ s = j ∨ s = k) := by
    rcases (spec a).mp ha with ea | ea | ea <;> rcases (spec b).mp hb with eb | eb | eb <;>
      subst a <;> subst b <;> first | contradiction | exact ⟨i, by assumption, by assumption, Or.inl rfl⟩ | exact ⟨j, by grind, by grind, Or.inr (Or.inl rfl)⟩ | exact ⟨k, by grind, by grind, Or.inr (Or.inr rfl)⟩
  obtain ⟨s, hsa, hsb, hs⟩ := pick
  refine ⟨s, hsa, hsb, ?_⟩
  have ea := (spec a).mp ha
  have eb := (spec b).mp hb
  intro x
  rw [spec]
  grind

private def front (p : Fin 2) : Fin 6 := ⟨p.val, by omega⟩

private def selectBoundary (H : Fin 2 → V) (S : Fin 4 → V) (b : Fin 6) : V :=
  if h : b.val < 2 then H ⟨b.val,h⟩ else S ⟨b.val-2,by omega⟩

private theorem select_front (H : Fin 2 → V) (S : Fin 4 → V) (p : Fin 2) :
    selectBoundary H S (front p) = H p := by simp [selectBoundary, front, p.isLt]

private theorem select_single (H : Fin 2 → V) (S : Fin 4 → V) (i : Fin 4) :
    selectBoundary H S (single i) = S i := by simp [selectBoundary, single, show ¬ (i.val + 2 < 2) by omega]

private theorem index_cases : ∀ b : Fin 6, (∃ p : Fin 2, b = front p) ∨
    (∃ i : Fin 4, b = single i) := by decide
private theorem hub_front : ∀ i : Fin 4, hub i = front (side i) := by decide
private theorem incident_front : ∀ (p : Fin 2) (i : Fin 4), incident (front p) i = true ↔ side i = p := by decide
private theorem incident_single : ∀ i j : Fin 4, incident (single i) j = true ↔ j = i := by decide
private theorem distinguish : ∀ a b : Fin 6, (∀ i : Fin 4, (incident a i = true ↔ incident b i = true)) → a = b := by decide

/-- A labeled cycle is the only graph input. The six exterior labels and
all their distinctness and adjacency properties are consequences. -/
theorem frame_exists (hc : Injective core) (hl : wholeLeave E core)
    (square : SquareFree E) (degree : ∀ i, degreeThree E (core i))
    (matching : ∀ i j, E (core i) (core j) ↔ j = mate i) : Nonempty (CubicFrame E core) := by
  let H (p : Fin 2) := Classical.choose (hub_exists hc hl p)
  have Hspec (p : Fin 2) : E (core (first p)) (H p) ∧ E (core (second p)) (H p) :=
    Classical.choose_spec (hub_exists hc hl p)
  have Hi (p : Fin 2) (i : Fin 4) : E (core i) (H p) ↔ side i = p := by
    constructor
    · intro h
      exact (same_side_of_neighbor hc hl h (Hspec p).1).trans (pair_facts p).2.1
    · intro e
      rcases (pair_members p i).mp e with rfl | rfl
      · exact (Hspec p).1
      · exact (Hspec p).2
  have Hout (p : Fin 2) (k : Fin 4) : H p ≠ core k := by
    intro e
    have hs := Hspec p
    rw [e] at hs
    have h1 := (matching _ _).mp hs.1
    have h2 := (matching _ _).mp hs.2
    exact (pair_facts p).1 (mates_injective _ _ (h1.symm.trans h2))
  have three (i : Fin 4) := third_neighbor (degree i) ((matching i _).mpr rfl)
    ((Hi (side i) i).mpr rfl) (Ne.symm (Hout _ _))
  let S (i : Fin 4) := Classical.choose (three i)
  have Sspec (i : Fin 4) := Classical.choose_spec (three i)
  change ∀ i, S i ≠ core (mate i) ∧ S i ≠ H (side i) ∧
    ∀ x, E (core i) x ↔ x = core (mate i) ∨ x = H (side i) ∨ x = S i at Sspec
  have Sedge (i : Fin 4) : E (core i) (S i) := (Sspec i).2.2 _ |>.mpr (Or.inr (Or.inr rfl))
  have Sout (i k : Fin 4) : S i ≠ core k := by
    intro e
    have se := Sedge i
    rw [e] at se
    exact (Sspec i).1 (e.trans (congrArg core ((matching i k).mp se)))
  have Si (k i : Fin 4) : E (core i) (S k) ↔ i = k := by
    constructor
    · intro h
      by_cases ik : i = k
      · exact ik
      · have sideEq := same_side_of_neighbor hc hl h (Sedge k)
        have sneq : core i ≠ core k := fun e => ik (hc e)
        have e := square (core i) (core k) (S k) (H (side k)) sneq h (Sedge k)
          ((Hi (side k) i).mpr sideEq) ((Hi (side k) k).mpr rfl)
        exact False.elim ((Sspec k).2.1 e)
    · intro e
      simpa only [e] using Sedge k
  let B := selectBoundary H S
  have inc (b : Fin 6) (i : Fin 4) : E (core i) (B b) ↔ incident b i = true := by
    rcases index_cases b with ⟨p,rfl⟩ | ⟨k,rfl⟩
    · exact (show E (core i) (selectBoundary H S (front p)) ↔ _ by
        rw [select_front, Hi, incident_front])
    · exact (show E (core i) (selectBoundary H S (single k)) ↔ _ by
        rw [select_single, Si, incident_single])
  refine ⟨{ boundary := B, injective := ?_, outside := ?_, neighbors := ?_ }⟩
  · intro a b e
    apply distinguish a b
    intro i
    rw [← inc, ← inc, e]
  · intro b i
    rcases index_cases b with ⟨p,rfl⟩ | ⟨k,rfl⟩
    · change selectBoundary H S (front p) ≠ core i
      rw [select_front]
      exact Hout p i
    · change selectBoundary H S (single k) ≠ core i
      rw [select_single]
      exact Sout k i
  · intro i x
    change E (core i) x ↔ x = core (mate i) ∨ x = selectBoundary H S (hub i) ∨ x = selectBoundary H S (single i)
    rw [hub_front, select_front, select_single]
    exact (Sspec i).2.2 x

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.frame_exists
