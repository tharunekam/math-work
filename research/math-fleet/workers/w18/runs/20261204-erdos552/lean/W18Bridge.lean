import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import W18Counting

/-!
# Graph witnesses for the four-cycle versus star Ramsey number

These are research helpers for Erdős 552(ii), not a solution of that problem.
The existing upstream proof of reduction R2.H1 already establishes its specialized
star/complement threshold. This file gives a general finite-vertex formulation,
and derives exact Ramsey obstruction criteria independently of the reductions.
-/

namespace W18Bridge

open SimpleGraph Finset

/-- A non-induced star with `n` leaves exists exactly at a vertex of degree at least `n`. -/
theorem star_isContained_iff_exists_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsContained G ↔
      ∃ v, n ≤ G.degree v := by
  classical
  rw [completeBipartiteGraph_isContained_iff]
  constructor
  · rintro ⟨left, right, hleft, hright, hbetween⟩
    simp only [Fintype.card_fin] at hleft hright
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hleft
    refine ⟨v, ?_⟩
    rw [← card_neighborFinset_eq_degree, ← hright]
    apply Finset.card_le_card
    intro w hw
    exact (mem_neighborFinset G v w).mpr (hbetween (by simp) hw)
  · rintro ⟨v, hv⟩
    obtain ⟨right, hsub, hcard⟩ := Finset.exists_subset_card_eq hv
    refine ⟨{v}, right, by simp, by simpa using hcard, ?_⟩
    intro a ha b hb
    have hav : a = v := by simpa using ha
    subst a
    exact (mem_neighborFinset G v b).mp (hsub hb)

/-- The complement star criterion without subtraction or an assumed vertex count split. -/
theorem compl_star_isContained_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ ↔
      ∃ v, G.degree v + n < Fintype.card V := by
  classical
  rw [star_isContained_iff_exists_degree]
  apply exists_congr
  intro v
  have hd := G.degree_lt_card_verts v
  rw [degree_compl]
  omega

/-- A graph has no complement star exactly when all its degrees meet the obstruction bound. -/
theorem not_compl_star_isContained_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ ↔
      ∀ v, Fintype.card V ≤ G.degree v + n := by
  classical
  rw [compl_star_isContained_iff]
  simp only [not_exists, not_lt]

/-- The actual two-colour graph Ramsey property at a specified finite size. -/
def RamseyAt {α β : Type*} (F : SimpleGraph α) (H : SimpleGraph β) (N : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin N), F.IsContained C ∨ H.IsContained Cᶜ

/-- A Ramsey property persists when the host vertex set grows. -/
theorem ramseyAt_mono {α β : Type*} {F : SimpleGraph α} {H : SimpleGraph β}
    {N M : ℕ} (h : RamseyAt F H N) (hNM : N ≤ M) : RamseyAt F H M := by
  intro C
  let e : Fin N ↪ Fin M := Fin.castLEEmb hNM
  let j : C.comap e ↪g C := SimpleGraph.Embedding.comap e C
  rcases h (C.comap e) with hF | hH
  · exact Or.inl (hF.trans ⟨j.toCopy⟩)
  · exact Or.inr (hH.trans ⟨(SimpleGraph.Embedding.complEquiv j).toCopy⟩)

/-- When a finite Ramsey bound exists, the infimum definition is equivalent to
the actual two-colour property at every proposed bound. -/
theorem graphRamsey_le_iff_ramseyAt {α β : Type*} [Fintype α] [Fintype β]
    (F : SimpleGraph α) (H : SimpleGraph β)
    (hfinite : ∃ M, RamseyAt F H M) (N : ℕ) :
    graphRamsey F H ≤ N ↔ RamseyAt F H N := by
  change sInf {M | RamseyAt F H M} ≤ N ↔ RamseyAt F H N
  constructor
  · intro h
    exact ramseyAt_mono (Nat.sInf_mem hfinite) h
  · intro h
    exact Nat.sInf_le (s := {M | RamseyAt F H M}) h

/-- An elementary finite Ramsey bound, derived from the minimum-degree Moore
bound rather than assuming finiteness of the defining set. -/
theorem c4_star_ramseyAt (n : ℕ) :
    RamseyAt (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) (2 * n + 2) := by
  classical
  intro G
  by_cases hC4 : (cycleGraph 4).IsContained G
  · exact Or.inl hC4
  right
  by_contra hstar
  have hdeg := (not_compl_star_isContained_iff G n).mp hstar
  simp only [Fintype.card_fin] at hdeg
  let : Nonempty (Fin (2 * n + 2)) := ⟨⟨0, by omega⟩⟩
  have hmoore := W18Counting.min_degree_moore_bound G hC4 (n + 2)
    (fun v => by have := hdeg v; omega)
  simp only [Fintype.card_fin] at hmoore
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub] at hmoore
  nlinarith

theorem c4_star_ramsey_le_two_mul_add_two (n : ℕ) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ≤ 2 * n + 2 :=
  Nat.sInf_le (c4_star_ramseyAt n)

/-- An exact minimum-degree formulation of a proposed Ramsey upper bound.
The statement handles `n = 0` and `N = 0` without additional hypotheses. -/
theorem c4_star_ramsey_le_iff (n N : ℕ) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ≤ N ↔
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        ¬ (cycleGraph 4).IsContained G → ∃ v, G.degree v + n < N := by
  classical
  rw [graphRamsey_le_iff_ramseyAt _ _ ⟨2 * n + 2, c4_star_ramseyAt n⟩]
  constructor
  · intro h G _ hC4
    rcases h G with hcycle | hstar
    · exact False.elim (hC4 hcycle)
    · simpa only [Fintype.card_fin] using (compl_star_isContained_iff G n).mp hstar
  · intro h G
    by_cases hC4 : (cycleGraph 4).IsContained G
    · exact Or.inl hC4
    · exact Or.inr ((compl_star_isContained_iff G n).mpr
        (by simpa only [Fintype.card_fin] using h G hC4))

/-- A C₄-free graph with sufficiently high minimum degree is an actual Ramsey
lower-bound witness. This uses the finite Ramsey property proved above. -/
theorem lt_c4_star_ramsey_of_witness {n N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (hdeg : ∀ v, N ≤ G.degree v + n) :
    N < graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) := by
  by_contra h
  have hle := Nat.le_of_not_gt h
  obtain ⟨v, hv⟩ := (c4_star_ramsey_le_iff n N).mp hle G hC4
  have := hdeg v
  omega

/-- On `n + d` vertices the lower-bound condition is minimum degree at least `d`. -/
theorem lt_c4_star_ramsey_of_min_degree {n d : ℕ}
    (G : SimpleGraph (Fin (n + d))) [DecidableRel G.Adj]
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hdeg : ∀ v, d ≤ G.degree v) :
    n + d < graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) :=
  lt_c4_star_ramsey_of_witness G hC4 (fun v => by have := hdeg v; omega)

/-- The obstruction criterion is independent of the presentation of the finite
vertex type. This form is useful for algebraically constructed graphs. -/
theorem lt_c4_star_ramsey_of_finite_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (hdeg : ∀ v, Fintype.card V ≤ G.degree v + n) :
    Fintype.card V <
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) := by
  classical
  let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let e : G ≃g H := G.overFinIso rfl
  apply lt_c4_star_ramsey_of_witness H
  · intro h
    exact hC4 (h.trans ⟨e.symm.toCopy⟩)
  · intro v
    have h := hdeg (e.symm v)
    have heq : H.degree v = G.degree (e.symm v) := by
      exact (e.symm.degree_eq v).symm
    simpa only [heq] using h

/-- Every proposed strict lower bound has such a graph witness as well. -/
theorem lt_c4_star_ramsey_iff_witness (n N : ℕ) :
    N < graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ↔
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        ¬ (cycleGraph 4).IsContained G ∧ ∀ v, N ≤ G.degree v + n := by
  classical
  constructor
  · intro h
    have hnot : ¬ RamseyAt (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) N := by
      intro hRamsey
      exact (not_le_of_gt h) (Nat.sInf_le hRamsey)
    obtain ⟨G, hG⟩ := not_forall.mp hnot
    refine ⟨G, inferInstance, ?_, ?_⟩
    · intro hC4
      exact hG (Or.inl hC4)
    · have hstar : ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ :=
        fun hS => hG (Or.inr hS)
      simpa only [Fintype.card_fin] using (not_compl_star_isContained_iff G n).mp hstar
  · rintro ⟨G, _, hC4, hdeg⟩
    exact lt_c4_star_ramsey_of_witness G hC4 hdeg

end W18Bridge

#print axioms W18Bridge.star_isContained_iff_exists_degree
#print axioms W18Bridge.compl_star_isContained_iff
#print axioms W18Bridge.not_compl_star_isContained_iff
#print axioms W18Bridge.ramseyAt_mono
#print axioms W18Bridge.graphRamsey_le_iff_ramseyAt
#print axioms W18Bridge.c4_star_ramseyAt
#print axioms W18Bridge.c4_star_ramsey_le_two_mul_add_two
#print axioms W18Bridge.c4_star_ramsey_le_iff
#print axioms W18Bridge.lt_c4_star_ramsey_of_witness
#print axioms W18Bridge.lt_c4_star_ramsey_of_min_degree
#print axioms W18Bridge.lt_c4_star_ramsey_of_finite_witness
#print axioms W18Bridge.lt_c4_star_ramsey_iff_witness
