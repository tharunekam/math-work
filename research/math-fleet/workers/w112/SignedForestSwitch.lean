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
    convert h using 1
    abel
termination_by height v
decreasing_by exact lower v hv

/-- The signed two-component matrix with rows (1,1) and (2,1) has
unimodular image in any abelian group. -/
theorem two_component_unit (S : AddSubgroup G) {a b : G}
    (chord : a + b ∈ S) (triple : a + a + b ∈ S) : a ∈ S ∧ b ∈ S := by
  have first := S.sub_mem triple chord
  have ha : a ∈ S := by
    convert first using 1
    abel
  have second := S.sub_mem chord ha
  refine ⟨ha, ?_⟩
  convert second using 1
  abel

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
  have hpair : base false + base true ∈ S := by
    convert c using 1
    abel
  have h := S.sub_mem triple (S.add_mem (S.add_mem di dj) dk)
  have hthree : base false + base false + base true ∈ S := by
    convert h using 1
    abel
  obtain ⟨ha, hb⟩ := two_component_unit S hpair hthree
  intro t
  have hbase : base (side t) ∈ S := by
    cases side t
    · exact ha
    · exact hb
  simpa using S.add_mem (inComponent t) hbase

/-- Consecutive residuals when the omitted edge in a negative cycle moves
past a rooted tree of signed weight `w`. -/
def signedSweep (s : ℤ) : List ℤ → List ℤ
  | [] => [s]
  | w :: ws => s :: signedSweep (s - 2*w) ws

private theorem oddWalkHitsUnit (ws : List ℤ) (s : ℤ)
    (bounded : ∀ w ∈ ws, -1 ≤ w ∧ w ≤ 1) (odd : s % 2 = 1)
    (crossing : (0 < s ∧ s - 2*ws.sum ≤ 0) ∨ (s < 0 ∧ 0 ≤ s - 2*ws.sum)) :
    1 ∈ signedSweep s ws ∨ -1 ∈ signedSweep s ws := by
  induction ws generalizing s with
  | nil =>
    simp only [List.sum_nil, mul_zero, sub_zero] at crossing
    omega
  | cons w ws ih =>
    by_cases hp : s = 1
    · exact Or.inl (by simp [signedSweep, hp])
    by_cases hn : s = -1
    · exact Or.inr (by simp [signedSweep, hn])
    have hw := bounded w (by simp)
    have rest : ∀ v ∈ ws, -1 ≤ v ∧ v ≤ 1 := fun v hv =>
      bounded v (List.mem_cons_of_mem _ hv)
    have end_eq : s - 2*(w :: ws).sum = s - 2*w - 2*ws.sum := by
      rw [List.sum_cons]
      ring
    rw [end_eq] at crossing
    have newOdd : (s - 2*w) % 2 = 1 := by omega
    have step : (0 < s - 2*w ∧ s - 2*w - 2*ws.sum ≤ 0) ∨
        (s - 2*w < 0 ∧ 0 ≤ s - 2*w - 2*ws.sum) := by omega
    rcases ih (s - 2*w) rest newOdd step with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- For an odd physical row around a negative cycle, if each rooted tree
contributes signed weight zero or a unit, some omitted edge gives unit residual. -/
theorem odd_cycle_sweep_has_unit (ws : List ℤ)
    (bounded : ∀ w ∈ ws, -1 ≤ w ∧ w ≤ 1) (odd : ws.sum % 2 = 1) :
    1 ∈ signedSweep ws.sum ws ∨ -1 ∈ signedSweep ws.sum ws := by
  apply oddWalkHitsUnit ws ws.sum bounded odd
  omega

end W112.SignedForestSwitch
