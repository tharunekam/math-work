import ShortRow
import Mathlib.Data.Fintype.Card

namespace W402.ShortCycleBound

open SimpleGraph

def positionOfLabel (arc label : ℕ) : ℕ :=
  if label = 0 then 0 else if label = 1 then arc else if label ≤ arc then label - 1 else label

def labelOfPosition (arc position : ℕ) : ℕ :=
  if position = 0 then 0 else if position = arc then 1
  else if position < arc then position + 1 else position

def initialEdges (arc : ℕ) : EdgeList :=
  (List.range 16).map fun j => (labelOfPosition arc j, labelOfPosition arc ((j+1)%16))

private def forward (p q : Fin 16) : ℕ := (q.val + 16 - p.val) % 16

def separation (p q : Fin 16) : ℕ := min (forward p q) (forward q p)

private def layout (p q i : Fin 16) : Fin 16 :=
  let t := positionOfLabel (separation p q) i.val
  if forward p q ≤ 8 then ⟨(p.val + t)%16, Nat.mod_lt _ (by decide)⟩
  else ⟨(p.val + 16 - t)%16, Nat.mod_lt _ (by decide)⟩

private def ground (p q : Fin 16) : Prop :=
  1 ≤ separation p q ∧ separation p q ≤ 8 ∧ layout p q 0 = p ∧ layout p q 1 = q ∧
  (∀ i j : Fin 16, layout p q i = layout p q j → i = j) ∧
  ∀ j : Fin 16,
    let a := labelOfPosition (separation p q) j.val
    let b := labelOfPosition (separation p q) ((j.val+1)%16)
    a < 16 ∧ b < 16 ∧
      (cycleGraph 16).Adj (layout p q ⟨a%16, Nat.mod_lt _ (by decide)⟩)
        (layout p q ⟨b%16, Nat.mod_lt _ (by decide)⟩)

private instance (p q : Fin 16) : Decidable (ground p q) := by
  unfold ground
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_layouts : ∀ p q : Fin 16, p ≠ q → ground p q := by decide +kernel

/-- On at most sixteen vertices, the image of a sixteen-cycle contains both exceptional vertices. -/
theorem place_sixteen {V : Type*} [Fintype V] (G : SimpleGraph V) {a b : V}
    (distinct : a ≠ b) (cap : Fintype.card V ≤ 16) (contained : cycleGraph 16 ⊑ G) :
    ∃ d, 1 ≤ d ∧ d ≤ 8 ∧ ∃ xs, Placement G a b xs 16 (initialEdges d) := by
  obtain ⟨f⟩ := contained
  have onto : Function.Surjective f := by
    by_contra missing
    have large := Fintype.card_lt_of_injective_not_surjective f f.injective missing
    simp only [Fintype.card_fin] at large
    omega
  obtain ⟨p, ha⟩ := onto a
  obtain ⟨q, hb⟩ := onto b
  have different : p ≠ q := fun eq => distinct (ha.symm.trans ((congrArg f eq).trans hb))
  obtain ⟨lo, hi, atZero, atOne, injective, edges⟩ := all_layouts p q different
  let label : Fin 16 → V := fun i => f (layout p q i)
  let xs := List.ofFn label
  have size : xs.length = 16 := by simp [xs]
  have lookup (i : ℕ) (bound : i < 16) : name xs a i = label ⟨i,bound⟩ := by
    have room : i < xs.length := by omega
    rw [name_at xs a room]
    simp only [xs, List.getElem_ofFn]
  refine ⟨separation p q, lo, hi, xs, size, ?_, ?_, ?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have e : label ⟨i.val, by omega⟩ = label ⟨j.val, by omega⟩ := by
      simpa only [xs, List.getElem_ofFn] using eq
    exact Fin.ext (congrArg Fin.val (injective _ _ (f.injective e)))
  · apply List.ext_getElem
    · simp [size]
    · intro i _ small
      have lt : i < 2 := by simpa using small
      have alternatives : i = 0 ∨ i = 1 := by omega
      rcases alternatives with rfl | rfl <;> simp [xs, label, atZero, atOne, ha, hb]
  · intro e member
    obtain ⟨j, inside, same⟩ := List.mem_map.mp member
    subst e
    have bound := List.mem_range.mp inside
    obtain ⟨left, right, sends⟩ := edges ⟨j,bound⟩
    refine ⟨left, right, ?_⟩
    rw [lookup _ left, lookup _ right]
    apply f.toHom.map_rel'
    simpa only [Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] using sends

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.place_sixteen
