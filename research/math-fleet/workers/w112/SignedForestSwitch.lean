import Mathlib

/-!
# Recovering a unit from a signed tree exchange

Remove an edge of a spanning tree, and orient the vertex generators using the
original tree. Inside each of the resulting components all oriented generators
agree modulo the retained tree rows. An inconsistent chord crosses the cut
with two equal signs. A physical row with three equal signs, split two to one
across the cut, then forces both component generators into the integral span.
-/

namespace W112.SignedForestSwitch

variable {V G : Type*} [AddCommGroup G]

/-- Parent differences of a rooted forest identify each generator with its
root modulo any integral subgroup containing those differences. -/
theorem difference_to_root_mem (S : AddSubgroup G) (x : V → G)
    (parent root : V → V) (height : V → ℕ)
    (lower : ∀ v, v ≠ root v → height (parent v) < height v)
    (same : ∀ v, v ≠ root v → root (parent v) = root v)
    (edge : ∀ v, v ≠ root v → x v - x (parent v) ∈ S)
    (v : V) : x v - x (root v) ∈ S := by
  by_cases hv : v = root v
  · rw [← hv, sub_self]
    exact S.zero_mem
  · have next := difference_to_root_mem S x parent root height lower same edge (parent v)
    rw [same v hv] at next
    have h := S.add_mem (edge v hv) next
    convert h using 1 <;> abel
termination_by height v

/-- The signed two-component matrix with rows (1,1) and (2,1) has
unimodular image in any abelian group. -/
theorem two_component_unit (S : AddSubgroup G) {a b : G}
    (chord : a + b ∈ S) (triple : a + a + b ∈ S) : a ∈ S ∧ b ∈ S := by
  have first := S.sub_mem triple chord
  have ha : a ∈ S := by convert first using 1 <;> abel
  have second := S.sub_mem chord ha
  exact ⟨ha, by convert second using 1 <;> abel⟩

/-- A crossing negative chord and a coherently oriented physical triple with
a two-to-one cut split generate both component roots and every vertex.
The variables name actual terms of the retained rows. -/
theorem axes_mem_of_crossing_triple (S : AddSubgroup G) (x : V → G)
    (side : V → Bool) (base : Bool → G)
    (inComponent : ∀ v, x v - base (side v) ∈ S)
    (u v i j k : V) (hu : side u = false) (hv : side v = true)
    (hi : side i = false) (hj : side j = false) (hk : side k = true)
    (chord : x u + x v ∈ S) (triple : x i + x j + x k ∈ S) :
    ∀ t, x t ∈ S := by
  have du := inComponent u
  have dv := inComponent v
  have di := inComponent i
  have dj := inComponent j
  have dk := inComponent k
  rw [hu] at du
  rw [hv] at dv
  rw [hi] at di
  rw [hj] at dj
  rw [hk] at dk
  have c := S.sub_mem chord (S.add_mem du dv)
  have hpair : base false + base true ∈ S := by convert c using 1 <;> abel
  have h := S.sub_mem triple (S.add_mem (S.add_mem di dj) dk)
  have hthree : base false + base false + base true ∈ S := by convert h using 1 <;> abel
  obtain ⟨ha, hb⟩ := two_component_unit S hpair hthree
  intro t
  have hbase : base (side t) ∈ S := by
    cases side t
    · exact ha
    · exact hb
  simpa using S.add_mem (inComponent t) hbase

end W112.SignedForestSwitch
