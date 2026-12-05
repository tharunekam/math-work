import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! W67 generation 1, disjoint scheduled helper: the two-extra-vertex
Schönheim pair-cover bound. This is a candidate for the pinned checker,
not a root solution or a claim that the bound is sharp in general. -/

namespace FleetHelpers.TwoMorePairCover

/-- A pair cover by d-sets requires at least ceil((n-1)/(d-1))
blocks through each vertex. Double count the incidences. -/
theorem pair_cover_incidence_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset (Finset V)) (d : ℕ) (hd : 2 ≤ d)
    (hn : 2 ≤ Fintype.card V)
    (uniform : ∀ B ∈ D, B.card = d)
    (cover : ∀ a b : V, a ≠ b → ∃ B ∈ D, a ∈ B ∧ b ∈ B) :
    Fintype.card V * ((Fintype.card V - 2) / (d - 1) + 1) ≤ D.card * d := by
  classical
  let U : Finset V := Finset.univ
  let q := (Fintype.card V - 2) / (d - 1) + 1
  let G (a : V) := D.filter (fun B => a ∈ B)
  have hdegree (a : V) : q ≤ (G a).card := by
    have hc : U.erase a ⊆ (G a).biUnion (fun B => B.erase a) := by
      intro b hb
      obtain ⟨B, hBD, haB, hbB⟩ := cover a b (Ne.symm (Finset.mem_erase.mp hb).1)
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBD, haB⟩,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, hbB⟩⟩
    have hs (B : Finset V) (hB : B ∈ G a) : (B.erase a).card = d - 1 := by
      obtain ⟨hBD, haB⟩ := Finset.mem_filter.mp hB
      rw [Finset.card_erase_of_mem haB, uniform B hBD]
    have hcount : Fintype.card V - 1 ≤ (G a).card * (d - 1) := calc
      _ = (U.erase a).card := by simp [U]
      _ ≤ ((G a).biUnion (fun B => B.erase a)).card := Finset.card_le_card hc
      _ ≤ ∑ B ∈ G a, (B.erase a).card := Finset.card_biUnion_le
      _ = ∑ _B ∈ G a, (d - 1) := Finset.sum_congr rfl hs
      _ = _ := by simp
    have hlt : (Fintype.card V - 2) / (d - 1) < (G a).card :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < d - 1)).mpr (by omega)
    dsimp [q]
    omega
  have hcol (a : V) : (G a).card = ∑ B ∈ D, if a ∈ B then 1 else 0 := by
    simp only [G, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hrow (B : Finset V) (hB : B ∈ D) :
      (∑ a ∈ U, if a ∈ B then (1 : ℕ) else 0) = d := by
    have heq : U.filter (fun a => a ∈ B) = B := by ext a; simp [U]
    rw [← Finset.sum_filter, heq, ← Finset.card_eq_sum_ones, uniform B hB]
  change Fintype.card V * q ≤ D.card * d
  calc
    _ = ∑ _a ∈ U, q := by simp [U]
    _ ≤ ∑ a ∈ U, (G a).card := Finset.sum_le_sum (fun a _ => hdegree a)
    _ = ∑ a ∈ U, ∑ B ∈ D, if a ∈ B then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun a _ => hcol a)
    _ = ∑ B ∈ D, ∑ a ∈ U, if a ∈ B then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _B ∈ D, d := Finset.sum_congr rfl hrow
    _ = _ := by simp

/-- On k+2 vertices, the complements of missing r-edges cover all pairs.
The nested ceiling bound can improve the ordinary incidence bound. -/
theorem cliqueExtremalNumber_two_more_le {k r : ℕ} (hr : r ≤ k) :
    Hypergraph.cliqueExtremalNumber (k + 2) r k ≤
      (k + 2).choose r -
        (((k + 2) * (k / (k + 1 - r) + 1) - 1) / (k + 2 - r) + 1) := by
  classical
  let U : Finset (Fin (k + 2)) := Finset.univ
  let E := U.powersetCard r
  let d := k + 2 - r
  let q := k / (k + 1 - r) + 1
  have hd : 2 ≤ d := by dsimp [d]; omega
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  obtain ⟨hpow, hfree⟩ :=
    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hH
  have hsub : H ⊆ E := Finset.mem_powerset.mp hpow
  let M := E \ H
  let D := M.image (fun e => U \ e)
  have hu (B : Finset (Fin (k + 2))) (hB : B ∈ D) : B.card = d := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨heU, her⟩ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1
    rw [Finset.card_sdiff_of_subset heU, her]
    simp [U, d]
  have hcover (a b : Fin (k + 2)) (hab : a ≠ b) :
      ∃ B ∈ D, a ∈ B ∧ b ∈ B := by
    let S := (U.erase a).erase b
    have hb : b ∈ U.erase a := by simp [U, Ne.symm hab]
    have hS : S.card = k := by
      dsimp [S]
      rw [Finset.card_erase_of_mem hb,
        Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    have hm : ∃ e ∈ S.powersetCard r, e ∉ H := by
      by_contra! hh
      exact hfree ⟨S, hS, hh⟩
    obtain ⟨e, he, heH⟩ := hm
    obtain ⟨heS, her⟩ := Finset.mem_powersetCard.mp he
    have heE : e ∈ E := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, her⟩
    have heM : e ∈ M := Finset.mem_sdiff.mpr ⟨heE, heH⟩
    refine ⟨U \ e, Finset.mem_image.mpr ⟨e, heM, rfl⟩, ?_, ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ha => ?_⟩
      exact Finset.notMem_erase a U ((Finset.mem_erase.mp (heS ha)).2)
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb' => ?_⟩
      exact Finset.notMem_erase b (U.erase a) (heS hb')
  have hbnd := pair_cover_incidence_bound D d hd
    (by simp : 2 ≤ Fintype.card (Fin (k + 2))) hu hcover
  have hden : d - 1 = k + 1 - r := by dsimp [d]; omega
  have hbnd' : (k + 2) * q ≤ D.card * d := by
    simpa [q, hden] using hbnd
  have hDM : D.card ≤ M.card := by simpa [D] using (Finset.card_image_le
    (s := M) (f := fun e => U \ e))
  have hprod := hbnd'.trans (Nat.mul_le_mul_right d hDM)
  have hpos : 0 < (k + 2) * q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hlt : ((k + 2) * q - 1) / d < M.card :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
      ((Nat.sub_lt hpos (by decide : 0 < 1)).trans_le hprod)
  have hM : M.card = (k + 2).choose r - H.card := by
    change (E \ H).card = _
    rw [Finset.card_sdiff_of_subset hsub]
    simp [E, U]
  have hHle : H.card ≤ (k + 2).choose r := by
    simpa [E, U] using Finset.card_le_card hsub
  change H.card ≤ (k + 2).choose r - (((k + 2) * q - 1) / d + 1)
  omega

/-- This covers the 6-vertex tetrahedron upper bound without enumeration. -/
theorem six_three_four_le :
    Hypergraph.cliqueExtremalNumber 6 3 4 ≤ 14 := by
  exact cliqueExtremalNumber_two_more_le (k := 4) (r := 3) (by decide)

/-- Fano-plane parameters: at most 28 four-edges on seven vertices. -/
theorem seven_four_five_le :
    Hypergraph.cliqueExtremalNumber 7 4 5 ≤ 28 := by
  exact cliqueExtremalNumber_two_more_le (k := 5) (r := 4) (by decide)

end FleetHelpers.TwoMorePairCover
