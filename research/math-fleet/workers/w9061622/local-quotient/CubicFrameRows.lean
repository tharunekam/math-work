module

public import CubicFrame
import all CubicCycleBoundary

public section

namespace Erdos552.HostCubic

open CubicCycleBoundary
variable {V : Type} {E : V → V → Prop} {core : Fin 4 → V}

private def pack (a b c d e f : Bool) : Row :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat)%64,
    Nat.mod_lt _ (by decide)⟩

private theorem unpack : ∀ a b c d e f : Bool,
    entry (pack a b c d e f) 0 = a ∧ entry (pack a b c d e f) 1 = b ∧
    entry (pack a b c d e f) 2 = c ∧ entry (pack a b c d e f) 3 = d ∧
    entry (pack a b c d e f) 4 = e ∧ entry (pack a b c d e f) 5 = f := by decide

private def encode (f : Fin 6 → Bool) : Row := pack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

private theorem encode_spec (f : Fin 6 → Bool) (b : Fin 6) : entry (encode f) b = f b := by
  have h := unpack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  have all : ∀ b : Fin 6, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by decide
  rcases all b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2

private theorem hsDifferent : ∀ i : Fin 4, hub i ≠ single i := by decide
private theorem incident_labels : ∀ b i, incident b i = true ↔ b = hub i ∨ b = single i := by decide
private theorem uniqueBits : ∀ a b c : Bool,
    (a = true ∨ b = true ∨ c = true) → ¬ (a = true ∧ b = true) →
    ¬ (a = true ∧ c = true) → ¬ (b = true ∧ c = true) →
    a.toNat + b.toNat + c.toNat = 1 := by decide

/-- Every edge among the six boundary vertices, and every edge from a
vertex beyond the frame to that boundary, agrees with the explicit model. -/
theorem frame_edge_shape (F : CubicFrame E core) (hl : wholeLeave E core)
    (loopless : ∀ v, ¬ E v v) (symm : ∀ v w, E v w → E w v) (square : SquareFree E) :
    (∀ b d, E (F.boundary b) (F.boundary d) ↔ entry (cycleRow b) d = true) ∧
    (∀ x, (∀ i, x ≠ core i) → (∀ b, x ≠ F.boundary b) →
      ∀ d : Fin 6, E x (F.boundary d) ↔ d.val < 2) := by
  classical
  let bits (x : V) (b : Fin 6) := decide (E x (F.boundary b))
  let row (x : V) := encode (bits x)
  have rowSpec (x : V) (b : Fin 6) : entry (row x) b = true ↔ E x (F.boundary b) := by
    change entry (encode (bits x)) b = true ↔ _
    rw [encode_spec]
    exact Iff.of_eq decide_eq_true_eq
  have meet (x : V) (out : ∀ i, x ≠ core i) (i : Fin 4) : ∃ w, E (core i) w ∧ E x w := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j, e, _⟩ := (hl i x (Ne.symm (out i))).mp h
    exact out j e
  have count (x : V) (out : ∀ i, x ≠ core i) (i : Fin 4) :
      (decide (E x (core (mate i)))).toNat + (entry (row x) (hub i)).toNat +
        (entry (row x) (single i)).toNat = 1 := by
    have A := (F.neighbors i (core (mate i))).mpr (Or.inl rfl)
    have B := (F.neighbors i (F.boundary (hub i))).mpr (Or.inr (Or.inl rfl))
    have C := (F.neighbors i (F.boundary (single i))).mpr (Or.inr (Or.inr rfl))
    have sq := square (core i) x
    apply uniqueBits
    · obtain ⟨w, hw, hx⟩ := meet x out i
      rcases (F.neighbors i w).mp hw with rfl | rfl | rfl
      · exact Or.inl (decide_eq_true hx)
      · exact Or.inr (Or.inl ((rowSpec _ _).mpr hx))
      · exact Or.inr (Or.inr ((rowSpec _ _).mpr hx))
    · rintro ⟨ha,hb⟩
      exact F.outside (hub i) (mate i) (sq _ _ (Ne.symm (out i)) B ((rowSpec _ _).mp hb) A (of_decide_eq_true ha))
    · rintro ⟨ha,hc⟩
      exact F.outside (single i) (mate i) (sq _ _ (Ne.symm (out i)) C ((rowSpec _ _).mp hc) A (of_decide_eq_true ha))
    · rintro ⟨hb,hc⟩
      exact hsDifferent i (F.injective (sq _ _ (Ne.symm (out i)) B ((rowSpec _ _).mp hb) C ((rowSpec _ _).mp hc)))
  have incidence (b : Fin 6) (i : Fin 4) : decide (E (F.boundary b) (core i)) = incident b i := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, incident_labels]
    constructor
    · intro h
      rcases (F.neighbors i _).mp (symm _ _ h) with e | e | e
      · exact False.elim (F.outside _ _ e)
      · exact Or.inl (F.injective e)
      · exact Or.inr (F.injective e)
    · intro h
      apply symm
      apply (F.neighbors i _).mpr
      rcases h with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  let boundaryRow (b : Fin 6) := row (F.boundary b)
  have shape : ∀ b, boundaryRow b = cycleRow b := by
    apply forced_boundary
    · intro w
      apply Bool.eq_false_iff.mpr
      intro h
      exact loopless _ ((rowSpec _ _).mp h)
    · intro b c
      exact Bool.eq_iff_iff.mpr (((rowSpec _ _).trans ⟨symm _ _, symm _ _⟩).trans (rowSpec _ _).symm)
    · intro b i
      have h := count (F.boundary b) (F.outside b) i
      rw [incidence] at h
      exact h
  have extraShape (x : V) (oc : ∀ i, x ≠ core i) (ob : ∀ b, x ≠ F.boundary b) : row x = 3 := by
    apply forced_silent_row
    · intro i
      have nope : ¬ E x (core (mate i)) := by
        intro h
        rcases (F.neighbors _ _).mp (symm _ _ h) with e | e | e
        · exact oc _ e
        · exact ob _ e
        · exact ob _ e
      simpa only [decide_eq_false nope, Bool.toNat_false, Nat.zero_add] using count x oc i
    · rintro ⟨ha,hb⟩
      have h24 := square x (F.boundary 0) (F.boundary 2) (F.boundary 4) (ob _)
        ((rowSpec _ _).mp ha) ((rowSpec _ _).mp (show entry (boundaryRow 0) 2 = true by rw [shape]; decide))
        ((rowSpec _ _).mp hb) ((rowSpec _ _).mp (show entry (boundaryRow 0) 4 = true by rw [shape]; decide))
      exact (show (2 : Fin 6) ≠ 4 by decide) (F.injective h24)
    · rintro ⟨ha,hb⟩
      have h35 := square x (F.boundary 1) (F.boundary 3) (F.boundary 5) (ob _)
        ((rowSpec _ _).mp ha) ((rowSpec _ _).mp (show entry (boundaryRow 1) 3 = true by rw [shape]; decide))
        ((rowSpec _ _).mp hb) ((rowSpec _ _).mp (show entry (boundaryRow 1) 5 = true by rw [shape]; decide))
      exact (show (3 : Fin 6) ≠ 5 by decide) (F.injective h35)
  constructor
  · intro b d
    exact ((rowSpec _ _).symm.trans (show entry (boundaryRow b) d = true ↔ _ by rw [shape]))
  · intro x oc ob d
    have extraBits : ∀ b : Fin 6, entry 3 b = true ↔ b.val < 2 := by decide
    rw [← rowSpec, extraShape x oc ob]
    exact extraBits d

/-- At most one host vertex lies outside both the cycle and its boundary. -/
theorem outside_unique (F : CubicFrame E core) (hl : wholeLeave E core)
    (loopless : ∀ v, ¬ E v v) (symm : ∀ v w, E v w → E w v) (square : SquareFree E)
    (u v : V) (uc : ∀ i, u ≠ core i) (ub : ∀ b, u ≠ F.boundary b)
    (vc : ∀ i, v ≠ core i) (vb : ∀ b, v ≠ F.boundary b) : u = v := by
  have extra := (frame_edge_shape F hl loopless symm square).2
  have hubsDistinct : F.boundary 0 ≠ F.boundary 1 := fun e => (show (0 : Fin 6) ≠ 1 by decide) (F.injective e)
  apply square (F.boundary 0) (F.boundary 1) u v hubsDistinct
  · exact symm _ _ ((extra u uc ub 0).mpr (by decide))
  · exact symm _ _ ((extra u uc ub 1).mpr (by decide))
  · exact symm _ _ ((extra v vc vb 0).mpr (by decide))
  · exact symm _ _ ((extra v vc vb 1).mpr (by decide))

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.outside_unique

#print axioms Erdos552.HostCubic.frame_edge_shape
