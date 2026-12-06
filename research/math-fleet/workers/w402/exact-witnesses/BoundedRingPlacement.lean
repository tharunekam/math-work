import BoundedRingLayout
import CycleEnumeration

namespace W402.ShortCycleBound

open SimpleGraph

/-- Transport the labelled finite certificate to an arbitrary graph on up to eighteen vertices. -/
theorem place_bounded_ring {V : Type*} [Fintype V] (G : SimpleGraph V) {a b : V}
    (different : a ≠ b) (cap : Fintype.card V ≤ 18) (ring : cycleGraph 16 ⊑ G) :
    ∃ d, 1 ≤ d ∧ d ≤ 10 ∧ (d = 9 → 17 ≤ Fintype.card V) ∧ (d = 10 → 18 ≤ Fintype.card V) ∧
      ∃ u v, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
        ∃ ys, Placement G u v ys (Fintype.card V) (boundedRingEdges (Fintype.card V) d) := by
  let n := Fintype.card V
  have lower : 16 ≤ n := by
    obtain ⟨f⟩ := ring
    simpa only [n, Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  obtain ⟨xs, distinct, size, complete, ringEdges⟩ := enumerate_cycle G a ring
  obtain ⟨pi, pia, pa⟩ := index_of_mem xs a (complete a)
  obtain ⟨qi, qia, qb⟩ := index_of_mem xs a (complete b)
  let p : Fin n := ⟨pi, size ▸ pia⟩
  let q : Fin n := ⟨qi, size ▸ qia⟩
  have pq : p ≠ q := by
    intro same
    have indices : pi = qi := congrArg Fin.val same
    exact different (pa.symm.trans ((congrArg (name xs a) indices).trans qb))
  obtain ⟨positive,bounded,nine,ten,pair,inside,unique,edges⟩ := all_bounded_layouts lower cap p q pq
  let m := sourcePosition n pi qi
  let label : Fin n → V := fun i => name xs a (m i.val)
  let ys := List.ofFn label
  let left := name xs a (m 0)
  let right := name xs a (m 1)
  have length : ys.length = n := by simp [ys]
  have label_injective : Function.Injective label := by
    intro i j eq
    have hi : m i.val < xs.length := size.symm ▸ inside i
    have hj : m j.val < xs.length := size.symm ▸ inside j
    have values : xs.get ⟨m i.val, hi⟩ = xs.get ⟨m j.val, hj⟩ := by
      simpa only [label, name_at xs a hi, name_at xs a hj, List.get_eq_getElem] using eq
    exact unique i j (congrArg Fin.val (distinct.injective_get values))
  have oriented : (left = a ∧ right = b) ∨ (left = b ∧ right = a) := by
    rcases pair with h | h
    · exact Or.inl ⟨(congrArg (name xs a) h.1).trans pa, (congrArg (name xs a) h.2).trans qb⟩
    · exact Or.inr ⟨(congrArg (name xs a) h.1).trans qb, (congrArg (name xs a) h.2).trans pa⟩
  have lookup (i : ℕ) (hi : i < n) : name ys left i = label ⟨i,hi⟩ := by
    have room : i < ys.length := length.symm ▸ hi
    rw [name_at ys left room]
    simp only [ys, List.getElem_ofFn]
  refine ⟨markingCase pi qi, positive, bounded, nine, ten, left, right, oriented, ys, length, ?_, ?_, ?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have values : label ⟨i.val, by omega⟩ = label ⟨j.val, by omega⟩ := by
      simpa only [ys, List.getElem_ofFn] using eq
    exact Fin.ext (congrArg Fin.val (label_injective values))
  · apply List.ext_getElem
    · simp [length]
      omega
    · intro i _ small
      have before : i < 2 := by simpa using small
      have cases' : i = 0 ∨ i = 1 := by omega
      rcases cases' with rfl | rfl <;> simp [ys, label, left, right]
  · intro e member
    obtain ⟨j, bound, eq⟩ := List.mem_map.mp member
    subst e
    have within := List.mem_range.mp bound
    obtain ⟨u,v,sourceU,sourceV,adj⟩ := edges ⟨j,within⟩
    refine ⟨u,v,?_⟩
    rw [lookup _ u, lookup _ v]
    apply ringEdges (⟨_,sourceU⟩ : Fin 16) (⟨_,sourceV⟩ : Fin 16)
    simpa only [Nat.mod_eq_of_lt sourceU, Nat.mod_eq_of_lt sourceV] using adj

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.place_bounded_ring
