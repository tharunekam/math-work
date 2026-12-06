import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Finite graph consequences of the oriented detours around an empty cube
edge. Unused directions are allowed: all population bounds count only
vertices of positive degree. -/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.EmptyLinkBounds

noncomputable section

variable {V : Type*} [Fintype V]

/-- Axes actually used by the link. -/
def active (L : SimpleGraph V) : Finset V :=
  univ.filter fun v => 0 < L.degree v

@[simp] theorem mem_active (L : SimpleGraph V) (v : V) :
    v ∈ active L ↔ 0 < L.degree v := by simp [active]

theorem neighbors_active (L : SimpleGraph V) (v : V) :
    L.neighborFinset v ⊆ active L := by
  intro w hw
  exact (mem_active L w).mpr ((L.mem_neighborFinset v w).mp hw).degree_pos_right

def IndependentThree (L : SimpleGraph V) : Prop :=
  ∀ v, L.degree v = 3 → ∀ a b, L.Adj v a → L.Adj v b → ¬ L.Adj a b

/-- At each used neighbor j of i, choose a detour arrow j→r within N(i).
Its endpoints are nonadjacent in the link. No reverse arrow is permitted. -/
structure DetourOrientation (L : SimpleGraph V) where
  arrow : V → V → V → Prop
  step : ∀ i j, L.Adj i j →
    ∃ r, L.Adj i r ∧ r ≠ j ∧ ¬ L.Adj j r ∧ arrow i j r
  asymmetric : ∀ i j r, arrow i j r → ¬ arrow i r j

omit [Fintype V] in
private theorem card_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  classical
  simp [hab, hac, hbc]

theorem min_three (L : SimpleGraph V) (O : DetourOrientation L)
    (i : V) (hi : 0 < L.degree i) : 3 ≤ L.degree i := by
  obtain ⟨j, hj⟩ := (L.degree_pos_iff_exists_adj i).mp hi
  obtain ⟨r, hr, hrj, _, hjr⟩ := O.step i j hj
  obtain ⟨s, hs, hsr, _, hrs⟩ := O.step i r hr
  have hsj : s ≠ j := by
    intro he
    exact O.asymmetric i j r hjr (he ▸ hrs)
  have hsub : ({j, r, s} : Finset V) ⊆ L.neighborFinset i := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h
    · subst t
      exact (L.mem_neighborFinset i j).mpr hj
    · subst t
      exact (L.mem_neighborFinset i r).mpr hr
    · subst t
      exact (L.mem_neighborFinset i s).mpr hs
  simpa only [card_triple hrj.symm hsj.symm hsr.symm,
    L.card_neighborFinset_eq_degree i] using Finset.card_le_card hsub

theorem independent_three (L : SimpleGraph V) (O : DetourOrientation L) :
    IndependentThree L := by
  intro i hi a b ha hb hab
  have hne : a ≠ b := hab.ne
  obtain ⟨r, hr, hra, hnar, har⟩ := O.step i a ha
  have hrb : r ≠ b := by rintro rfl; exact hnar hab
  have hset : ({a, b, r} : Finset V) = L.neighborFinset i := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · subst t
        exact (L.mem_neighborFinset i a).mpr ha
      · subst t
        exact (L.mem_neighborFinset i b).mpr hb
      · subst t
        exact (L.mem_neighborFinset i r).mpr hr
    · rw [L.card_neighborFinset_eq_degree i, hi, card_triple hne hra.symm hrb.symm]
  have casesN (t : V) (ht : L.Adj i t) : t = a ∨ t = b ∨ t = r := by
    have hm := (L.mem_neighborFinset i t).mpr ht
    rw [← hset] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  obtain ⟨s, hs, hsb, hnbs, hbs⟩ := O.step i b hb
  have hsr : s = r := by
    rcases casesN s hs with e | e | e
    · subst s; exact False.elim (hnbs hab.symm)
    · exact False.elim (hsb e)
    · exact e
  subst s
  obtain ⟨t, ht, htr, _, hrt⟩ := O.step i r hr
  rcases casesN t ht with e | e | e
  · subst t; exact O.asymmetric i a r har hrt
  · subst t; exact O.asymmetric i b r hbs hrt
  · exact htr e

theorem degree_sum_on_active (L : SimpleGraph V) :
    ∑ v ∈ active L, L.degree v = 2 * L.edgeFinset.card := by
  calc
    ∑ v ∈ active L, L.degree v = ∑ v : V, L.degree v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have hn : ¬ 0 < L.degree v := fun h => hv ((mem_active L v).mpr h)
      omega
    _ = 2 * L.edgeFinset.card := L.sum_degrees_eq_twice_card_edges

theorem min_times_card_le (L : SimpleGraph V) (m : Nat)
    (hmin : ∀ v, 0 < L.degree v → m ≤ L.degree v) :
    (active L).card * m ≤ 2 * L.edgeFinset.card := by
  calc
    (active L).card * m = ∑ _v ∈ active L, m := by simp
    _ ≤ ∑ v ∈ active L, L.degree v :=
      Finset.sum_le_sum fun v hv => hmin v ((mem_active L v).mp hv)
    _ = 2 * L.edgeFinset.card := degree_sum_on_active L

private theorem neighbor_disjoint (L : SimpleGraph V) (hind : IndependentThree L)
    {v w : V} (hv : L.degree v = 3) (hw : L.Adj v w) :
    Disjoint (L.neighborFinset v) (L.neighborFinset w) := by
  apply Finset.disjoint_left.mpr
  intro a hav haw
  exact hind v hv w a hw ((L.mem_neighborFinset v a).mp hav)
    ((L.mem_neighborFinset w a).mp haw)

private theorem union_bound (L : SimpleGraph V) {v w : V}
    (h : Disjoint (L.neighborFinset v) (L.neighborFinset w)) :
    L.degree v + L.degree w ≤ (active L).card := by
  have hsub : L.neighborFinset v ∪ L.neighborFinset w ⊆ active L :=
    Finset.union_subset (neighbors_active L v) (neighbors_active L w)
  simpa only [Finset.card_union_of_disjoint h, L.card_neighborFinset_eq_degree] using
    Finset.card_le_card hsub

/-- Every nonempty finite graph satisfying the two local link consequences
has at least nine edges, regardless of the number of unused axes. -/
theorem nine_edges (L : SimpleGraph V) (hne : ∃ v, 0 < L.degree v)
    (hmin : ∀ v, 0 < L.degree v → 3 ≤ L.degree v) (hind : IndependentThree L) :
    9 ≤ L.edgeFinset.card := by
  by_cases hex : ∃ v, L.degree v = 3
  · obtain ⟨v, hv⟩ := hex
    obtain ⟨w, hw⟩ := (L.degree_pos_iff_exists_adj v).mp (by omega)
    have hcards := union_bound L (neighbor_disjoint L hind hv hw)
    have hm := hmin w hw.degree_pos_right
    have he := min_times_card_le L 3 hmin
    omega
  · have hfour (v : V) (hv : 0 < L.degree v) : 4 ≤ L.degree v := by
      have hm := hmin v hv
      have hne3 : L.degree v ≠ 3 := fun h => hex ⟨v,h⟩
      omega
    obtain ⟨v, hv⟩ := hne
    have hs : insert v (L.neighborFinset v) ⊆ active L :=
      Finset.insert_subset ((mem_active L v).mpr hv) (neighbors_active L v)
    have hc := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (L.notMem_neighborFinset_self v),
      L.card_neighborFinset_eq_degree v] at hc
    have hm := hfour v hv
    have he := min_times_card_le L 4 hfour
    omega

theorem nine_edges_of_orientation (L : SimpleGraph V)
    (O : DetourOrientation L) (hne : ∃ v, 0 < L.degree v) :
    9 ≤ L.edgeFinset.card :=
  nine_edges L hne (min_three L O) (independent_three L O)

/-- A path of two successive arrows produces a vertex with three distinct
active non-neighbors (including itself). -/
theorem exists_degree_add_three_le (L : SimpleGraph V) (O : DetourOrientation L)
    (hne : ∃ v, 0 < L.degree v) :
    ∃ r, 0 < L.degree r ∧ L.degree r + 3 ≤ (active L).card := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj⟩ := (L.degree_pos_iff_exists_adj i).mp hi
  obtain ⟨r, hr, hrj, hjr, ha⟩ := O.step i j hj
  obtain ⟨s, hs, hsr, hrs, hb⟩ := O.step i r hr
  have hsj : s ≠ j := by
    intro he
    exact O.asymmetric i j r ha (he ▸ hb)
  let X : Finset V := {j, r, s}
  have hcard : X.card = 3 := card_triple hrj.symm hsj.symm hsr.symm
  have hactive : X ⊆ active L := by
    intro t ht
    change t ∈ ({j, r, s} : Finset V) at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h
    · subst t
      exact (mem_active L j).mpr hj.degree_pos_right
    · subst t
      exact (mem_active L r).mpr hr.degree_pos_right
    · subst t
      exact (mem_active L s).mpr hs.degree_pos_right
  have hdis : Disjoint (L.neighborFinset r) X := by
    apply Finset.disjoint_left.mpr
    intro t ht hx
    have hadj := (L.mem_neighborFinset r t).mp ht
    change t ∈ ({j, r, s} : Finset V) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · subst t
      exact hjr hadj.symm
    · subst t
      exact L.loopless.irrefl r hadj
    · subst t
      exact hrs hadj
  have hsub : L.neighborFinset r ∪ X ⊆ active L :=
    Finset.union_subset (neighbors_active L r) hactive
  refine ⟨r, hr.degree_pos_right, ?_⟩
  simpa only [Finset.card_union_of_disjoint hdis, hcard, L.card_neighborFinset_eq_degree]
    using Finset.card_le_card hsub

/-- If at most six directions are used, the entire positive link is K₃,₃.
The two returned parts are explicit disjoint finsets partitioning the used
axes, each of size three, and the identities give every neighbor set. -/
theorem complete_bipartite_of_active_le_six (L : SimpleGraph V)
    (O : DetourOrientation L) (hne : ∃ v, 0 < L.degree v)
    (hcap : (active L).card ≤ 6) :
    ∃ A B : Finset V, A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
      A ∪ B = active L ∧
      (∀ a ∈ A, L.neighborFinset a = B) ∧
      (∀ b ∈ B, L.neighborFinset b = A) := by
  classical
  obtain ⟨v, hv0, hsmall⟩ := exists_degree_add_three_le L O hne
  have hthree := min_three L O v hv0
  have hv : L.degree v = 3 := by omega
  have hsize : (active L).card = 6 := by omega
  let A := L.neighborFinset v
  let B := active L \ A
  have hA : A.card = 3 := by simpa only [A, L.card_neighborFinset_eq_degree v] using hv
  have hAin : A ⊆ active L := neighbors_active L v
  have hB : B.card = 3 := by
    change (active L \ A).card = 3
    rw [Finset.card_sdiff_of_subset hAin, hsize, hA]
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  have hunion : A ∪ B = active L := by
    ext a
    by_cases ha : a ∈ A
    · simp [ha, hAin ha]
    · simp [B, ha]
  have hind := independent_three L O
  have hrow (a : V) (ha : a ∈ A) : L.neighborFinset a = B := by
    have hva := (L.mem_neighborFinset v a).mp ha
    have hsep := neighbor_disjoint L hind hv hva
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨neighbors_active L a hx,
        fun hxa => Finset.disjoint_left.mp hsep hxa hx⟩
    · have hm := min_three L O a hva.degree_pos_right
      simpa only [hB, L.card_neighborFinset_eq_degree a] using hm
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have haRow := hrow a ha
  have haDeg : L.degree a = 3 := by
    have hc := congrArg Finset.card haRow
    simpa only [L.card_neighborFinset_eq_degree a, hB] using hc
  have hback (b : V) (hb : b ∈ B) : L.neighborFinset b = A := by
    have hab : L.Adj a b := (L.mem_neighborFinset a b).mp (haRow.symm ▸ hb)
    have hsep := neighbor_disjoint L hind haDeg hab
    apply Finset.Subset.antisymm
    · intro x hx
      have hxpos := neighbors_active L b hx
      rw [← hunion] at hxpos
      rcases Finset.mem_union.mp hxpos with hxa | hxb
      · exact hxa
      · have hna : x ∈ L.neighborFinset a := haRow.symm ▸ hxb
        exact False.elim (Finset.disjoint_left.mp hsep hna hx)
    · intro x hx
      have hxrow := hrow x hx
      have hxb : L.Adj x b := (L.mem_neighborFinset x b).mp (hxrow.symm ▸ hb)
      exact (L.mem_neighborFinset b x).mpr hxb.symm
  exact ⟨A, B, hA, hB, hdis, hunion, hrow, hback⟩

#print axioms independent_three
#print axioms nine_edges
#print axioms nine_edges_of_orientation
#print axioms complete_bipartite_of_active_le_six

end

end MathFleet.W58.EmptyLinkBounds
