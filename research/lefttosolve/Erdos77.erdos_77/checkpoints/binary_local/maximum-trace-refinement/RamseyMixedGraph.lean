import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Opposite-color common neighbors, with a red pole first and a blue pole second. -/
def mixedCount (u v : V) : ℕ :=
  ((G.neighborFinset u) ∩ (Gᶜ.neighborFinset v)).card

/-- Each red neighbor of the first pole is a red neighbor of the second,
a blue neighbor of the second, or the second pole itself. -/
theorem mixed_partition (u v : V) :
    mixedCount G u v + ((G.neighborFinset u) ∩ (G.neighborFinset v)).card +
      (if G.Adj u v then 1 else 0) = G.degree u := by
  classical
  let S := G.neighborFinset u
  let T := G.neighborFinset v
  have sides : (G.neighborFinset u) ∩ (Gᶜ.neighborFinset v) = (S \ T).erase v := by
    ext x
    simp only [S,T,Finset.mem_inter,Finset.mem_erase,Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hx,hvx,hnot⟩
      exact ⟨Ne.symm hvx,hx,hnot⟩
    · rintro ⟨hxv,hu,hnot⟩
      exact ⟨hu,Ne.symm hxv,hnot⟩
  change ((G.neighborFinset u) ∩ (Gᶜ.neighborFinset v)).card + (S ∩ T).card +
    (if G.Adj u v then 1 else 0) = S.card
  rw [sides]
  have count := Finset.card_sdiff_add_card_inter S T
  by_cases edge : G.Adj u v
  · have hv : v ∈ S \ T := Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_neighborFinset.mpr edge,
      fun h => G.loopless v (SimpleGraph.mem_neighborFinset.mp h)⟩
    have one := Finset.card_erase_add_one hv
    rw [if_pos edge]
    omega
  · have hv : v ∉ S \ T := fun h => edge (SimpleGraph.mem_neighborFinset.mp (Finset.mem_sdiff.mp h).1)
    rw [if_neg edge,Finset.erase_eq_of_notMem hv]
    omega

/-- Swapping the poles measures exactly their red degree difference. -/
theorem mixed_reversal (u v : V) :
    mixedCount G u v + G.degree v = mixedCount G v u + G.degree u := by
  classical
  have f := mixed_partition G u v
  have g := mixed_partition G v u
  rw [Finset.inter_comm (G.neighborFinset v) (G.neighborFinset u)] at g
  by_cases edge : G.Adj u v
  · rw [if_pos edge] at f
    rw [if_pos edge.symm] at g
    omega
  · rw [if_neg edge] at f
    rw [if_neg (fun e => edge e.symm)] at g
    omega

/-- Count the edges across the cut between the red and blue neighborhoods
of one pole. A red crossing is charged to its red-side endpoint and a blue
crossing to its blue-side endpoint. -/
theorem anchored_mixed_sum (v : V) :
    G.degree v * Gᶜ.degree v =
      (∑ x ∈ G.neighborFinset v, mixedCount G x v) +
      ∑ y ∈ Gᶜ.neighborFinset v, mixedCount G v y := by
  classical
  let R := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have redpart (x : V) : mixedCount G x v = (B.filter (G.Adj x)).card := by
    apply congrArg Finset.card
    ext y
    simp only [B,Finset.mem_inter,Finset.mem_filter,SimpleGraph.mem_neighborFinset,and_comm]
  have bluepart (y : V) (hy : y ∈ B) :
      mixedCount G v y = (R.filter (fun x => ¬ G.Adj x y)).card := by
    apply congrArg Finset.card
    ext x
    simp only [R,Finset.mem_inter,Finset.mem_filter,SimpleGraph.mem_neighborFinset,
      SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hvr,_,hxy⟩
      exact ⟨hvr,fun e => hxy e.symm⟩
    · rintro ⟨hvr,hxy⟩
      refine ⟨hvr,?_,fun e => hxy e.symm⟩
      rintro rfl
      exact (SimpleGraph.mem_neighborFinset.mp hy).2 hvr
  have swap : (∑ x ∈ R, (B.filter (fun y => ¬ G.Adj x y)).card) =
      ∑ y ∈ B, (R.filter (fun x => ¬ G.Adj x y)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x y => ¬ G.Adj x y)
  change R.card * B.card = (∑ x ∈ R, mixedCount G x v) + ∑ y ∈ B, mixedCount G v y
  rw [Finset.sum_congr rfl (fun x _ => redpart x),Finset.sum_congr rfl bluepart,←swap,
    ←Finset.sum_add_distrib]
  simp only [Finset.card_filter_add_card_filter_not,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

/-- A cap on every opposite-color intersection bounds the degree product
at every vertex, with no extremal-degree assumption. -/
theorem degree_product_of_mixed_cap (D : ℕ) (cap : ∀ u v, mixedCount G u v ≤ D) (v : V) :
    G.degree v * Gᶜ.degree v ≤ (Fintype.card V - 1) * D := by
  classical
  have red := Finset.sum_le_sum (s := G.neighborFinset v) (fun x _ => cap x v)
  have blue := Finset.sum_le_sum (s := Gᶜ.neighborFinset v) (fun y _ => cap v y)
  have rg := G.degree_lt_card_verts v
  have size : G.degree v + Gᶜ.degree v = Fintype.card V-1 := by
    rw [SimpleGraph.degree_compl]
    omega
  rw [anchored_mixed_sum,←size,Nat.add_mul]
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree]
    using Nat.add_le_add red blue

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_partition
#print axioms Erdos77Overlap.mixed_reversal
#print axioms Erdos77Overlap.anchored_mixed_sum
#print axioms Erdos77Overlap.degree_product_of_mixed_cap
