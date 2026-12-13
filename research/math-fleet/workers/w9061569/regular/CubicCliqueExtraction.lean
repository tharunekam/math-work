import Mathlib

namespace Erdos552

/-- Two balanced incidence supports must differ at many positions if a
point in their difference has many neighbors among the marked vertices.
The injection uses the actual unique-common-neighbor condition. -/
theorem cubic_clique_balanced_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z B C : Finset V) (x : V)
    (hxB : x ∈ B) (hxC : x ∉ C)
    (hunique : ∀ i j : V, i ≠ j → ∀ u v : V,
      G.Adj i u → G.Adj j u → G.Adj i v → G.Adj j v → u=v)
    (hbalance : ∀ z ∈ Z, (B.filter (fun y => G.Adj y z)).card =
      (C.filter (fun y => G.Adj y z)).card) :
    ((G.neighborFinset x).filter (fun z => z ∈ Z)).card ≤ (C \ B).card := by
  classical
  let U := (G.neighborFinset x).filter (fun z => z ∈ Z)
  have hex (z : ↥U) : ∃ y : V, y ∈ C \ B ∧ G.Adj y z := by
    have hz := Finset.mem_filter.mp z.property
    have hxz := (G.mem_neighborFinset x z).1 hz.1
    by_contra h
    push_neg at h
    have hsub : C.filter (fun y => G.Adj y z) ⊆
        (B.filter (fun y => G.Adj y z)).erase x := by
      intro y hy
      have hys := Finset.mem_filter.mp hy
      have hyB : y ∈ B := by
        by_contra hn
        exact h y (Finset.mem_sdiff.mpr ⟨hys.1, hn⟩) hys.2
      have hyx : y ≠ x := fun he => hxC (he ▸ hys.1)
      exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyB, hys.2⟩⟩
    have hle := Finset.card_le_card hsub
    have hmem : x ∈ B.filter (fun y => G.Adj y z) :=
      Finset.mem_filter.mpr ⟨hxB, hxz⟩
    have he := Finset.card_erase_add_one hmem
    have hb := hbalance z hz.2
    omega
  choose y hy using hex
  let f (z : ↥U) : ↥(C \ B) := ⟨y z, (hy z).1⟩
  have hinj : Function.Injective f := by
    intro z w h
    have hyw : y z = y w := congrArg (fun t : ↥(C \ B) => t.val) h
    have hxy : x ≠ y z := by
      intro he
      exact (Finset.mem_sdiff.mp (hy z).1).2 (he ▸ hxB)
    apply Subtype.ext
    exact hunique x (y z) hxy z w
      ((G.mem_neighborFinset x z).1 (Finset.mem_filter.mp z.property).1) (hy z).2
      ((G.mem_neighborFinset x w).1 (Finset.mem_filter.mp w.property).1)
      (by simpa only [hyw] using (hy w).2)
  simpa only [Fintype.card_coe, U] using Fintype.card_le_of_injective f hinj

/-- A positive marked-neighbor count forbids a point from any support
whose marked incidences are all zero. -/
theorem cubic_clique_zero_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z B : Finset V) (x : V)
    (hzero : ∀ z ∈ Z, (B.filter (fun y => G.Adj y z)).card = 0)
    (hpos : ((G.neighborFinset x).filter (fun z => z ∈ Z)).Nonempty) :
    x ∉ B := by
  intro hx
  obtain ⟨z, hz⟩ := hpos
  have hz' := Finset.mem_filter.mp hz
  have hxz := (G.mem_neighborFinset x z).1 hz'.1
  have hm : x ∈ B.filter (fun y => G.Adj y z) :=
    Finset.mem_filter.mpr ⟨hx, hxz⟩
  have hp := Finset.card_pos.mpr ⟨x, hm⟩
  have h := hzero z hz'.2
  omega

/-- Equal restricted closed-leave rows give genuine zero-codegree cliques,
not just a small numerical row-distance. -/
theorem cubic_clique_equal_rows {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Q : V → Finset V) (C W : Finset V)
    (hsub : C ⊆ W) (hdiag : ∀ v ∈ C, v ∈ Q v)
    (hrows : ∀ v ∈ C, ∀ w ∈ C, ∀ x ∈ W, x ∈ Q v ↔ x ∈ Q w)
    (hleave : ∀ v w : V, v ≠ w → w ∈ Q v → ∀ z : V,
      ¬ (G.Adj v z ∧ G.Adj w z)) :
    ∀ v ∈ C, ∀ w ∈ C, v ≠ w → ∀ z : V, ¬ (G.Adj v z ∧ G.Adj w z) := by
  intro v hv w hw hne z
  have hmem : w ∈ Q v := (hrows v hv w hw w (hsub hw)).2 (hdiag w hw)
  exact hleave v w hne hmem z

/-- One leave edge between two equal-row classes gives every cross edge. -/
theorem cubic_clique_cross_complete {V : Type*} [DecidableEq V]
    (Q : V → Finset V) (C D W : Finset V) (v₀ w₀ : V)
    (hC : C ⊆ W) (hD : D ⊆ W) (hv : v₀ ∈ C) (hw : w₀ ∈ D)
    (hsymm : ∀ v w : V, w ∈ Q v ↔ v ∈ Q w)
    (hc : ∀ v ∈ C, ∀ w ∈ C, ∀ x ∈ W, x ∈ Q v ↔ x ∈ Q w)
    (hd : ∀ v ∈ D, ∀ w ∈ D, ∀ x ∈ W, x ∈ Q v ↔ x ∈ Q w)
    (hedge : w₀ ∈ Q v₀) :
    ∀ v ∈ C, ∀ w ∈ D, w ∈ Q v := by
  intro v hv' w hw'
  have h1 : w₀ ∈ Q v := (hc v hv' v₀ hv w₀ (hD hw)).2 hedge
  have h2 : v ∈ Q w₀ := (hsymm v w₀).1 h1
  have h3 : v ∈ Q w := (hd w hw' w₀ hw v (hC hv')).2 h2
  exact (hsymm v w).2 h3

/-- The row-difference energy is controlled by the spectral trace defects
and row-degree variance; nonnegative high-row mass improves the budget. -/
theorem cubic_clique_energy_budget (c T s s₂ s₃ V H E R₂ R₃ : ℝ)
    (hc : 0 ≤ c) (hh : 0 ≤ H)
    (hvar : V = s₂-2*c*(s-H)+c^2*T)
    (htrace2 : |s-c*T| ≤ R₂)
    (htrace3 : |s₃-c*s| ≤ R₃)
    (he : E = 2*s₂-2*s₃) :
    E ≤ 2*V+2*c*R₂+2*R₃ := by
  have ha := (abs_le.mp htrace2).2
  have hb := (abs_le.mp htrace3).1
  have hmul := mul_le_mul_of_nonneg_left ha hc
  have hpos := mul_nonneg hc hh
  nlinarith only [hmul, hb, hpos, hvar, he]

/-- If the unmatched-edge budget is mostly internal to large zero-codegree
cliques, the remaining nonnegative integral cubic root must vanish. -/
theorem cubic_clique_theta_eliminate (theta M B E : ℤ)
    (htheta : 0 ≤ theta) (hB : 0 ≤ B) (hE : 0 ≤ E) (hsmall : B+2*E < M-B)
    (hledger : (theta+1)*M-E ≤ M+(theta+1)*B+E) :
    theta = 0 := by
  by_contra hn
  have ht : 1 ≤ theta := by omega
  have hm : 0 ≤ M-B := by omega
  have hp := mul_nonneg (show 0 ≤ theta-1 by omega) hm
  nlinarith only [hp, hledger, hsmall]

end Erdos552

#print axioms Erdos552.cubic_clique_balanced_support
#print axioms Erdos552.cubic_clique_zero_support
#print axioms Erdos552.cubic_clique_equal_rows
#print axioms Erdos552.cubic_clique_cross_complete
#print axioms Erdos552.cubic_clique_energy_budget
#print axioms Erdos552.cubic_clique_theta_eliminate
