import Mathlib

/-! Vertices are finite sets of coordinates. Each row consists of positive
and negative literals, with an optional identically false row. Undirected
rows are free in their own coordinates. The fibre argument only uses the
four-edge exclusion. -/
namespace MathFleet.W58.Subcube
open scoped symmDiff

variable {I : Type*} [DecidableEq I] [Fintype I]

structure Row (I : Type*) where
  enabled : Bool
  pos : Finset I
  neg : Finset I

def Row.Holds (r : Row I) (x : Finset I) : Prop :=
  r.enabled = true ∧ (∀ i ∈ r.pos, i ∈ x) ∧ (∀ i ∈ r.neg, i ∉ x)

def Row.FreeAt (r : Row I) (i : I) : Prop := i ∉ r.pos ∧ i ∉ r.neg

noncomputable def active (r : I → Row I) (x : Finset I) : Finset I := by
  classical
  exact Finset.univ.filter fun i => (r i).Holds x

omit [DecidableEq I] in
@[simp] theorem mem_active (r : I → Row I) (x : Finset I) (i : I) :
    i ∈ active r x ↔ (r i).Holds x := by
  classical
  simp [active]

def SquareFree (r : I → Row I) : Prop :=
  ∀ (x : Finset I) (i j : I), i ≠ j → (r i).Holds x → (r j).Holds x →
    (r i).Holds (x ∆ {j}) → (r j).Holds (x ∆ {i}) → False

/-- `B` records the coordinates toggled from a possible source to `y`. -/
noncomputable def fiber (r : I → Row I) (y : Finset I) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun B => B ⊆ active r (y ∆ B)

@[simp] theorem mem_fiber (r : I → Row I) (y B : Finset I) :
    B ∈ fiber r y ↔ B ⊆ active r (y ∆ B) := by
  classical
  simp [fiber]

omit [Fintype I] in
theorem Row.holds_toggle {r : Row I} {i : I} {x : Finset I}
    (hfree : r.FreeAt i) (hx : r.Holds x) : r.Holds (x ∆ {i}) := by
  refine ⟨hx.1, ?_, ?_⟩
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hfree.1 hk
    simpa [Finset.mem_symmDiff, hki] using hx.2.1 k hk
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hfree.2 hk
    simpa [Finset.mem_symmDiff, hki] using hx.2.2 k hk

omit [DecidableEq I] [Fintype I] in
/-- If two satisfying vertices disagree on a bit, no literal fixes it. -/
private theorem free_of_disagreement {r : Row I} {x z : Finset I} {k : I}
    (hx : r.Holds x) (hz : r.Holds z) (h : k ∈ x ↔ k ∉ z) : r.FreeAt k := by
  constructor
  · intro hk
    exact (h.mp (hx.2.1 k hk)) (hz.2.1 k hk)
  · intro hk
    exact hx.2.2 k hk (h.mpr (hz.2.2 k hk))

omit [Fintype I] in
private theorem different_toggles {y B C : Finset I} {k : I} (hb : k ∈ B) (hc : k ∉ C) :
    k ∈ y ∆ B ↔ k ∉ y ∆ C := by
  by_cases h : k ∈ y <;> simp [Finset.mem_symmDiff, h, hb, hc]

omit [Fintype I] in
private theorem trace_mem {P B T : Finset I} {k : I} (hk : k ∈ P) (h : P ∩ B = T) :
    k ∈ B ↔ k ∈ T := by
  calc
    k ∈ B ↔ k ∈ P ∩ B := by simp [hk]
    _ ↔ k ∈ T := by rw [h]

/-- The pair and both singleton traces cannot all occur at a fixed endpoint. -/
theorem fiber_not_shatters_pair (r : I → Row I) (hs : SquareFree r) (y : Finset I)
    {i j : I} (hij : i ≠ j) : ¬ (fiber r y).Shatters ({i,j} : Finset I) := by
  classical
  intro h
  let P : Finset I := {i,j}
  have hiP : i ∈ P := by simp [P]
  have hjP : j ∈ P := by simp [P]
  have hPi : ({i} : Finset I) ⊆ P := by simpa using hiP
  have hPj : ({j} : Finset I) ⊆ P := by simpa using hjP
  obtain ⟨B, hB, trB⟩ := h (t := P) Finset.Subset.rfl
  obtain ⟨L, hL, trL⟩ := h (t := {i}) hPi
  obtain ⟨R, hR, trR⟩ := h (t := {j}) hPj
  have hiB : i ∈ B := (trace_mem hiP trB).mpr hiP
  have hjB : j ∈ B := (trace_mem hjP trB).mpr hjP
  have hiL : i ∈ L := (trace_mem hiP trL).mpr (by simp)
  have hjR : j ∈ R := (trace_mem hjP trR).mpr (by simp)
  have hjL : j ∉ L := by
    intro hj
    have hji : j = i := by simpa using (trace_mem hjP trL).mp hj
    exact hij hji.symm
  have hiR : i ∉ R := by
    intro hi
    have hij' : i = j := by simpa using (trace_mem hiP trR).mp hi
    exact hij hij'
  have holds {S : Finset I} (hS : S ∈ fiber r y) {k : I} (hk : k ∈ S) :
      (r k).Holds (y ∆ S) :=
    (mem_active r _ k).mp ((mem_fiber r y S).mp hS hk)
  have hxi := holds hB hiB
  have hxj := holds hB hjB
  have rowI : (r i).FreeAt j := free_of_disagreement hxi (holds hL hiL) (different_toggles hjB hjL)
  have rowJ : (r j).FreeAt i := free_of_disagreement hxj (holds hR hjR) (different_toggles hiB hiR)
  exact hs (y ∆ B) i j hij hxi hxj (Row.holds_toggle rowI hxi) (Row.holds_toggle rowJ hxj)

#print axioms fiber_not_shatters_pair
end MathFleet.W58.Subcube
