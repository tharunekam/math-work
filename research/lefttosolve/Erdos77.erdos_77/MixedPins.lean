import Support

/-!
Mixed-color pinning decreases both forbidden clique sizes. The statements here
are finite graph bounds and exact incidence identities, not a Ramsey limit claim.
-/

namespace Erdos77Mixed

open Erdos77Moments Erdos77Deletion
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices adjacent in red to every vertex of `S` and in blue to every vertex of `T`. -/
def mixedCommon (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset V :=
  commonFinset G S ∩ commonFinset Gᶜ T

@[simp] theorem mem_mixedCommon (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (v : V) :
    v ∈ mixedCommon G S T ↔
      (∀ u ∈ S, G.Adj u v) ∧ (∀ w ∈ T, Gᶜ.Adj w v) := by
  simp only [mixedCommon, Finset.mem_inter, mem_commonFinset]

/-- Overlapping red and blue pins have no mixed common neighbor. -/
theorem mixedCommon_eq_empty_of_mem_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} {u : V} (huS : u ∈ S) (huT : u ∈ T) :
    mixedCommon G S T = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hv' := (mem_mixedCommon G S T v).mp hv
  exact (hv'.2 u huT).2 (hv'.1 u huS)

/-- Red and blue pins reduce the two Ramsey targets separately and exactly. -/
theorem mixedCommon_card_le_classicalRamsey_pred (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b k l : ℕ} (hak : a ≤ k) (hbl : b ≤ l)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree l)
    (S T : Finset V) (hS : G.IsNClique a S) (hT : Gᶜ.IsNClique b T) :
    (mixedCommon G S T).card ≤ SimpleGraph.classicalRamsey (k - a) (l - b) - 1 := by
  have hred := Erdos77Common.no_clique_subset_common
    (G := G) (s := S) (c := mixedCommon G S T) (a := a) (b := k - a)
    (by simpa only [Nat.add_sub_of_le hak] using hG) hS
    (fun u hu v hv => ((mem_mixedCommon G S T v).mp hv).1 u hu)
  have hblue := Erdos77Common.no_clique_subset_common
    (G := Gᶜ) (s := T) (c := mixedCommon G S T) (a := b) (b := l - b)
    (by simpa only [Nat.add_sub_of_le hbl] using hGc) hT
    (fun u hu v hv => ((mem_mixedCommon G S T v).mp hv).2 u hu)
  by_contra h
  have hR : SimpleGraph.classicalRamsey (k - a) (l - b) ≤ (mixedCommon G S T).card := by
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G
    (k - a) (l - b) (mixedCommon G S T) hR with ⟨U, hU, hclique⟩ | ⟨U, hU, hclique⟩
  · exact hred U hU hclique
  · exact hblue U hU hclique

/-- Equally sized opposite-color pins reach a genuinely smaller diagonal Ramsey number. -/
theorem mixedCommon_card_le_diagonalRamsey_pred (G : SimpleGraph V)
    [DecidableRel G.Adj] {s k : ℕ} (hsk : s ≤ k)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k)
    (S T : Finset V) (hS : G.IsNClique s S) (hT : Gᶜ.IsNClique s T) :
    (mixedCommon G S T).card ≤ SimpleGraph.diagonalRamsey (k - s) - 1 := by
  exact mixedCommon_card_le_classicalRamsey_pred G hsk hsk hG hGc S T hS hT


/-- Membership is equivalently containment of both pin sets in the corresponding neighborhoods. -/
theorem mem_mixedCommon_iff_subset_neighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (v : V) :
    v ∈ mixedCommon G S T ↔
      S ⊆ G.neighborFinset v ∧ T ⊆ Gᶜ.neighborFinset v := by
  rw [mem_mixedCommon]
  simp only [Finset.subset_iff, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hred, hblue⟩
    exact ⟨fun u hu => (hred u hu).symm, fun u hu => (hblue u hu).symm⟩
  · rintro ⟨hred, hblue⟩
    exact ⟨fun u hu => (hred hu).symm, fun u hu => (hblue hu).symm⟩

theorem mixedCommon_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    mixedCommon G S T = Finset.univ.filter
      (fun v => S ⊆ G.neighborFinset v ∧ T ⊆ Gᶜ.neighborFinset v) := by
  ext v
  simp only [mem_mixedCommon_iff_subset_neighborFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact mixed incidence count for any two finite families of pin sets. -/
theorem sum_mixedCommon_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (F H : Finset (Finset V)) :
    (∑ S ∈ F, ∑ T ∈ H, (mixedCommon G S T).card) =
      ∑ v : V,
        (F.filter (fun S => S ⊆ G.neighborFinset v)).card *
          (H.filter (fun T => T ⊆ Gᶜ.neighborFinset v)).card := by
  calc
    _ = ∑ P ∈ F.product H, (mixedCommon G P.1 P.2).card :=
      (Finset.sum_product' F H _).symm
    _ = _ := by
      simp_rw [mixedCommon_eq_filter]
      rw [sum_card_filter_swap]
      apply Finset.sum_congr rfl
      intro v _
      have hfilter :
          ((F.product H).filter (fun P =>
            P.1 ⊆ G.neighborFinset v ∧ P.2 ⊆ Gᶜ.neighborFinset v)) =
          (F.filter (fun S => S ⊆ G.neighborFinset v)).product
            (H.filter (fun T => T ⊆ Gᶜ.neighborFinset v)) := by
        ext P
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hF, hH⟩, hS, hT⟩
          exact ⟨⟨hF, hS⟩, hH, hT⟩
        · rintro ⟨⟨hF, hS⟩, hH, hT⟩
          exact ⟨⟨hF, hH⟩, hS, hT⟩
      rw [hfilter, Finset.product_eq_sprod, Finset.card_product]

/-- The mixed incidence identity specialized to red and blue clique families. -/
theorem sum_mixed_clique_common_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) :
    (∑ S ∈ cliquesIn G Finset.univ a,
      ∑ T ∈ cliquesIn Gᶜ Finset.univ b, (mixedCommon G S T).card) =
      ∑ v : V,
        (cliquesIn G (G.neighborFinset v) a).card *
          (cliquesIn Gᶜ (Gᶜ.neighborFinset v) b).card := by
  classical
  rw [sum_mixedCommon_card]
  simp_rw [← Erdos77Finite.cliquesIn_eq_filter_univ]

/-- The exact mixed incidence is bounded using the smaller diagonal Ramsey threshold. -/
theorem mixed_clique_incidence_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {s k : ℕ} (hsk : s ≤ k) (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k) :
    (∑ v : V,
      (cliquesIn G (G.neighborFinset v) s).card *
        (cliquesIn Gᶜ (Gᶜ.neighborFinset v) s).card) ≤
      (cliquesIn G Finset.univ s).card * (cliquesIn Gᶜ Finset.univ s).card *
        (SimpleGraph.diagonalRamsey (k - s) - 1) := by
  classical
  rw [← sum_mixed_clique_common_card G s s]
  calc
    _ ≤ ∑ _S ∈ cliquesIn G Finset.univ s,
        ∑ _T ∈ cliquesIn Gᶜ Finset.univ s,
          (SimpleGraph.diagonalRamsey (k - s) - 1) := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro T hT
      exact mixedCommon_card_le_diagonalRamsey_pred G hsk hG hGc S T
        ((mem_cliquesIn G Finset.univ S s).mp hS).2
        ((mem_cliquesIn Gᶜ Finset.univ T s).mp hT).2
    _ = _ := by simp [Nat.mul_assoc]


#print axioms mixedCommon_eq_empty_of_mem_inter
#print axioms mixedCommon_card_le_classicalRamsey_pred
#print axioms mixedCommon_card_le_diagonalRamsey_pred

#print axioms sum_mixedCommon_card
#print axioms sum_mixed_clique_common_card
#print axioms mixed_clique_incidence_le


/-- Double-count two incidences sharing one index. -/
theorem sum_filter_card_mul_swap {α β γ : Type*}
    (X : Finset α) (Y : Finset β) (Z : Finset γ)
    (P : α → β → Prop) [DecidableRel P]
    (Q : α → γ → Prop) [DecidableRel Q] :
    (∑ x ∈ X, (Y.filter (P x)).card * (Z.filter (Q x)).card) =
      ∑ y ∈ Y, ∑ z ∈ Z, (X.filter (fun x => P x y ∧ Q x z)).card := by
  calc
    _ = ∑ x ∈ X, ((Y.product Z).filter (fun p => P x p.1 ∧ Q x p.2)).card := by
      apply Finset.sum_congr rfl
      intro x _
      have hfilter :
          ((Y.product Z).filter (fun p => P x p.1 ∧ Q x p.2)) =
          (Y.filter (P x)).product (Z.filter (Q x)) := by
        ext p
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hY, hZ⟩, hP, hQ⟩
          exact ⟨⟨hY, hP⟩, hZ, hQ⟩
        · rintro ⟨⟨hY, hP⟩, hZ, hQ⟩
          exact ⟨⟨hY, hZ⟩, hP, hQ⟩
      rw [hfilter, Finset.product_eq_sprod, Finset.card_product]
    _ = ∑ p ∈ Y.product Z, (X.filter (fun x => P x p.1 ∧ Q x p.2)).card :=
      sum_card_filter_swap X (Y.product Z) _
    _ = _ := by
      simpa only [Finset.product_eq_sprod] using
        Finset.sum_product' Y Z (fun y z => (X.filter (fun x => P x y ∧ Q x z)).card)

/-- Exact mixed family incidence for ordered tuples, including repeated coordinates. -/
theorem sum_family_product_in_commonTuple (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (F H : Finset (Finset V)) :
    (∑ t : Fin q → V,
      (F.filter (fun S => S ⊆ commonTuple G t)).card *
        (H.filter (fun T => T ⊆ commonTuple Gᶜ t)).card) =
      ∑ S ∈ F, ∑ T ∈ H, (mixedCommon G S T).card ^ q := by
  rw [sum_filter_card_mul_swap]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  have hfilter :
      ((Finset.univ : Finset (Fin q → V)).filter
        (fun t => S ⊆ commonTuple G t ∧ T ⊆ commonTuple Gᶜ t)) =
      Finset.univ.filter (fun t : Fin q → V => ∀ i, t i ∈ mixedCommon G S T) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      subset_commonTuple_iff, mixedCommon, Finset.mem_inter, forall_and]
  rw [hfilter, card_tuples_mem]

/-- Exact mixed common-neighborhood moment, expressed as intersections of opposite-color neighborhoods. -/
theorem sum_commonTuple_card_mul (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (∑ t : Fin q → V, (commonTuple G t).card * (commonTuple Gᶜ t).card) =
      ∑ v : V, ∑ w : V, (G.neighborFinset v ∩ Gᶜ.neighborFinset w).card ^ q := by
  unfold commonTuple
  rw [sum_filter_card_mul_swap]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  have hfilter :
      ((Finset.univ : Finset (Fin q → V)).filter
        (fun t => (∀ i, G.Adj (t i) v) ∧ (∀ i, Gᶜ.Adj (t i) w))) =
      Finset.univ.filter (fun t : Fin q → V =>
        ∀ i, t i ∈ G.neighborFinset v ∩ Gᶜ.neighborFinset w) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, forall_and]
    exact and_congr (forall_congr' (fun i => G.adj_comm (t i) v))
      (forall_congr' (fun i => Gᶜ.adj_comm (t i) w))
  rw [hfilter, card_tuples_mem]

#print axioms sum_filter_card_mul_swap
#print axioms sum_family_product_in_commonTuple
#print axioms sum_commonTuple_card_mul

end Erdos77Mixed
