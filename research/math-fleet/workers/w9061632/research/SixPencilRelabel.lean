module
public import AbstractPencilChart
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace E19Twelve

/-- The geometric inputs are the five ordered pencil lines, their distinct
transversal hits, and the point missing every line. A cardinality check on each
private-tip set suffices to recover the six published masks simultaneously. -/
theorem relabel_six_pencil
    (B : Finset (Fin 13)) (L : Fin 5 → Finset (Fin 13))
    (v hole : Fin 13) (h : Fin 5 ≃ B) (vOff : v ∉ B) (xOff : hole ∉ B)
    (vOn : ∀ j, v ∈ L j) (xOut : ∀ j, hole ∉ L j)
    (meet : ∀ j, L j ∩ B = {(h j).val})
    (size : ∀ j, (((L j).erase v).erase (h j).val).card = if j = 0 then 2 else 1)
    (disj : ∀ j k, j ≠ k → Disjoint ((L j).erase v) ((L k).erase v)) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ (r : Fin 6) (u : Fin 13),
      decide (e u ∈ (if r.val = 0 then B else L ⟨r.val - 1, by omega⟩))
        = (standardPencilMask r).testBit u.val := by
  classical
  let Rest (j : Fin 5) := ((L j).erase v).erase (h j).val
  let key (j : Fin 5) : Fin (if j = 0 then 2 else 1) ≃ Rest j :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size j)).symm
  let tip (j : Fin 5) (t : Fin (if j = 0 then 2 else 1)) := ((key j) t).val
  have tip_mem (j : Fin 5) (t) : tip j t ∈ Rest j := ((key j) t).property
  have pencil (j : Fin 5) (t) : tip j t ∈ (L j).erase v :=
    Finset.mem_of_mem_erase (tip_mem j t)
  have tipOff (j : Fin 5) (t) : tip j t ∉ B := by
    intro inside
    have both : tip j t ∈ L j ∩ B :=
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (pencil j t),inside⟩
    rw [meet j] at both
    exact (Finset.mem_erase.mp (tip_mem j t)).1 (Finset.mem_singleton.mp both)
  have crossing (j : Fin 5) : (h j).val ∈ L j := by
    have on : (h j).val ∈ L j ∩ B := by rw [meet j]; exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp on).1
  have tip_owner {j k : Fin 5} {t} (inside : tip j t ∈ L k) : j = k := by
    by_contra ne
    exact Finset.disjoint_left.mp (disj j k ne) (pencil j t)
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (pencil j t)).1, inside⟩)
  let c : PencilChart (Fin 5) (Fin 13) (fun j => Fin (if j = 0 then 2 else 1)) :=
    { hole := hole, hub := v, crossing := fun j => (h j).val, tip := tip
      hole_hub := fun eq => xOut 0 (eq.symm ▸ vOn 0)
      hole_crossing := fun j eq => xOff (eq.symm ▸ (h j).property)
      hole_tip := fun j t eq => xOut j (eq.symm ▸ Finset.mem_of_mem_erase (pencil j t))
      hub_crossing := fun j eq => vOff (eq.symm ▸ (h j).property)
      hub_tip := fun j t eq => (Finset.mem_erase.mp (pencil j t)).1 eq.symm
      crossing_tip := fun j k t eq => tipOff k t (eq ▸ (h j).property)
      crossing_injective := fun j k eq => h.injective (Subtype.ext eq)
      tip_spoke := fun j k a t eq => tip_owner (eq.symm ▸ Finset.mem_of_mem_erase (pencil k t))
      tip_injective := fun j a t eq => (key j).injective (Subtype.ext eq) }
  let fn : Fin 13 → Fin 13 := fun x => c.realize (standardPencilPoint x)
  have injective : Function.Injective fn := fun _ _ eq => standardPencilInjection c eq
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective fn injective.bijective_of_finite
  have cross_owner {j k : Fin 5} (inside : (h j).val ∈ L k) : j = k := by
    have both := Finset.mem_inter.mpr (And.intro inside (h j).property)
    rw [meet k] at both
    exact h.injective (Subtype.ext (Finset.mem_singleton.mp both))
  refine ⟨e, ?_⟩
  intro row u
  rw [← standardPencilIncidence]
  change decide (c.realize (standardPencilPoint u) ∈ (if row.val = 0 then B else L ⟨row.val - 1, by omega⟩)) = (standardPencilPoint u).incident row
  generalize standardPencilPoint u = z
  have pred (hn : row.val ≠ 0) (j : Fin 5) : row.val = j.val + 1 ↔
      j = (⟨row.val - 1, by omega⟩ : Fin 5) := by
    constructor
    · intro h; apply Fin.ext; change j.val = row.val - 1; omega
    · intro h; have := congrArg Fin.val h; change j.val = row.val - 1 at this; omega
  cases z with
  | hole => by_cases hn : row.val = 0 <;> simp [PencilPoint.incident,PencilChart.realize,c,hn,xOff,xOut]
  | hub => by_cases hn : row.val = 0 <;> simp [PencilPoint.incident,PencilChart.realize,c,hn,vOff,vOn]
  | crossing j =>
    by_cases hn : row.val = 0
    · simp [PencilPoint.incident,PencilChart.realize,c,hn]
    · have cross_iff (k : Fin 5) : (h j).val ∈ L k ↔ j = k :=
        ⟨cross_owner,fun eq => eq ▸ crossing j⟩
      simp [PencilPoint.incident,PencilChart.realize,c,hn,cross_iff,pred hn]
  | tip j t =>
    by_cases hn : row.val = 0
    · simp [PencilPoint.incident,PencilChart.realize,c,hn,tipOff]
    · have tip_iff (k : Fin 5) : tip j t ∈ L k ↔ j = k :=
        ⟨tip_owner,fun eq => eq ▸ Finset.mem_of_mem_erase (pencil j t)⟩
      simp [PencilPoint.incident,PencilChart.realize,c,hn,tip_iff,pred hn]

#print axioms relabel_six_pencil
end E19Twelve
