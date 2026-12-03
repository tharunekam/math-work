import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

open Finset

namespace OMA.S_mo_20135

noncomputable section

instance graphDecidableAdj {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact (⊤ : SimpleGraph (Fin n)).edgeFinset

def sparse {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∀ S : Finset (Fin n), (G.edgeFinset ∩ S.sym2).card ≤ 2 * S.card

def locallySparse {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∀ S : Finset (Fin n), S.card ≤ k →
    (G.edgeFinset ∩ S.sym2).card ≤ 2 * S.card

def sparseGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter sparse

def localGraphs (n k : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (locallySparse k)

lemma card_allEdges (n : ℕ) : (allEdges n).card = n.choose 2 := by
  classical
  simpa only [allEdges, Fintype.card_fin] using
    (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

lemma edgeFinset_subset_allEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset ⊆ allEdges n := by
  classical
  exact SimpleGraph.edgeFinset_mono le_top

lemma edgeFinset_from_subset {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : E ⊆ allEdges n) : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeFinset = E := by
  classical
  ext e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Finset.mem_coe]
  exact ⟨And.left, fun he => ⟨he, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset (hE he)⟩⟩

lemma sparse_card_edges {n : ℕ} {G : SimpleGraph (Fin n)} (hG : sparse G) :
    G.edgeFinset.card ≤ 2 * n := by
  classical
  simpa [sparse] using hG Finset.univ

lemma card_restriction_comap_le {m n : ℕ} (f : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin m)) :
    ((G.comap f).edgeFinset ∩ S.sym2).card ≤
      (G.edgeFinset ∩ (S.map f).sym2).card := by
  classical
  have hs : ((G.comap f).edgeFinset ∩ S.sym2).map f.sym2Map ⊆
      G.edgeFinset ∩ (S.map f).sym2 := by
    intro e he
    obtain ⟨e, he0, rfl⟩ := Finset.mem_map.mp he
    have he' := Finset.mem_inter.mp he0
    apply Finset.mem_inter.mpr
    constructor
    · have h := SimpleGraph.mem_edgeFinset.mp he'.1
      apply SimpleGraph.mem_edgeFinset.mpr
      induction e using Sym2.inductionOn with
      | _ a b => simpa using h
    · rw [Finset.sym2_map]
      exact Finset.mem_map.mpr ⟨e, he'.2, rfl⟩
  simpa only [Finset.card_map] using Finset.card_le_card hs

lemma sparse_comap {m n : ℕ} (f : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin n)) (hG : sparse G) : sparse (G.comap f) := by
  classical
  intro S
  calc
    ((G.comap f).edgeFinset ∩ S.sym2).card ≤
        (G.edgeFinset ∩ (S.map f).sym2).card := card_restriction_comap_le f G S
    _ ≤ 2 * (S.map f).card := hG _
    _ = 2 * S.card := by rw [Finset.card_map]

lemma locallySparse_comap_sparse {m n k : ℕ} (f : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin n)) (hG : locallySparse k G) (hm : m ≤ k) :
    sparse (G.comap f) := by
  classical
  intro S
  calc
    ((G.comap f).edgeFinset ∩ S.sym2).card ≤
        (G.edgeFinset ∩ (S.map f).sym2).card := card_restriction_comap_le f G S
    _ ≤ 2 * (S.map f).card := hG _ (by simpa using
        (show S.card ≤ m by simpa using Finset.card_le_univ S).trans hm)
    _ = 2 * S.card := by rw [Finset.card_map]

lemma card_small_subsets_le {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (hU : 1 ≤ U.card) :
    (U.powerset.filter (fun E => E.card ≤ r)).card ≤ (r + 1) * U.card ^ r := by
  classical
  have hsub : U.powerset.filter (fun E => E.card ≤ r) ⊆
      (Finset.range (r + 1)).biUnion (fun j => U.powersetCard j) := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    exact Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hE.1, rfl⟩⟩
  calc
    (U.powerset.filter (fun E => E.card ≤ r)).card ≤
        ((Finset.range (r + 1)).biUnion (fun j => U.powersetCard j)).card := card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (r + 1), (U.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (r + 1), U.card ^ r := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hU (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = (r + 1) * U.card ^ r := by simp

lemma card_sparseGraphs_le (n : ℕ) (hn : 2 ≤ n) :
    (sparseGraphs n).card ≤ (2 * n + 1) * (n.choose 2) ^ (2 * n) := by
  classical
  have hinj : Set.InjOn (fun G : SimpleGraph (Fin n) => G.edgeFinset) (↑(sparseGraphs n)) :=
    fun _ _ _ _ h => SimpleGraph.edgeFinset_inj.mp h
  have hsub : (sparseGraphs n).image (fun G => G.edgeFinset) ⊆
      (allEdges n).powerset.filter (fun E => E.card ≤ 2 * n) := by
    intro E hE
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hE
    simp only [sparseGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (edgeFinset_subset_allEdges G),
      sparse_card_edges hG⟩
  calc
    (sparseGraphs n).card = ((sparseGraphs n).image (fun G => G.edgeFinset)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((allEdges n).powerset.filter (fun E => E.card ≤ 2 * n)).card := card_le_card hsub
    _ ≤ (2 * n + 1) * (allEdges n).card ^ (2 * n) :=
      card_small_subsets_le _ _ (by rw [card_allEdges]; exact Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hn).ne')
    _ = _ := by rw [card_allEdges]

lemma card_sparseGraphs_le_pow (n : ℕ) (hn : 2 ≤ n) :
    (sparseGraphs n).card ≤ n ^ (6 * n) := by
  have hsq : 2 * n ≤ n ^ 2 := by nlinarith
  have hcube : 2 * n ^ 2 ≤ n ^ 3 := by
    calc
      2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
      _ = n ^ 3 := by rw [pow_succ]; exact Nat.mul_comm _ _
  have hp : 2 * n + 1 ≤ n ^ (2 * n) := by
    calc
      2 * n + 1 ≤ n ^ 3 := by nlinarith
      _ ≤ n ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    (sparseGraphs n).card ≤ (2 * n + 1) * (n.choose 2) ^ (2 * n) := card_sparseGraphs_le n hn
    _ ≤ n ^ (2 * n) * (n ^ 2) ^ (2 * n) :=
      Nat.mul_le_mul hp (Nat.pow_le_pow_left (Nat.choose_le_pow n 2) _)
    _ = n ^ (6 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega

lemma card_possible_edges (n : ℕ) (S : Finset (Fin n)) :
    ((allEdges n) ∩ S.sym2).card = S.card.choose 2 := by
  classical
  have h := congrArg Finset.card
    (SimpleGraph.map_edgeFinset_induce (G := (⊤ : SimpleGraph (Fin n)))
      (s := (↑S : Set (Fin n))))
  rw [Finset.card_map, Finset.toFinset_coe] at h
  have heq : (⊤ : SimpleGraph (Fin n)).induce (↑S : Set (Fin n)) = ⊤ :=
    SimpleGraph.induce_top _
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simpa only [allEdges, Fintype.card_coe] using h.symm

def goodEdges (n m k : ℕ) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact ((allEdges n).powersetCard m).filter (fun E =>
    ∀ S : Finset (Fin n), S.card ≤ k → (E ∩ S.sym2).card ≤ 2 * S.card)

lemma card_goodEdges_le_localGraphs (n m k : ℕ) :
    (goodEdges n m k).card ≤ (localGraphs n k).card := by
  classical
  apply Finset.card_le_card_of_injOn
    (fun E : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))
  · intro E hE
    obtain ⟨hE, hgood⟩ := Finset.mem_filter.mp hE
    have hsub := (Finset.mem_powersetCard.mp hE).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro S hS
    rw [edgeFinset_from_subset E hsub]
    exact hgood S hS
  · intro E hE F hF heq
    have hEsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1
    have hFsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).1
    have h := congrArg (fun G : SimpleGraph (Fin n) => G.edgeFinset) heq
    rwa [edgeFinset_from_subset E hEsub, edgeFinset_from_subset F hFsub] at h

end
end OMA.S_mo_20135
