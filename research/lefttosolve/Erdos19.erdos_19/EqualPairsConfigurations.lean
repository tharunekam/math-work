import TwoTransversalConfigurations
import OneBlockerSharedColor
import OneBlockerHall
import MatchingConfigurations
import FewPairsConfigurations

namespace Erdos19Packing

open Finset

/-- Both the pair family and the family of larger shared supports fit separately
in n colors. Their union may have more than n members. -/
def PairCountCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  8 ≤ n ∧ (K.filter fun A => A.card = 2).card ≤ n ∧ (K.filter fun A => 3 ≤ A.card).card ≤ n

/-- The graph of an EFL configuration is n-chromatic when n ≥ 8 and each
of the two support families has cardinality at most n. -/
theorem pair_count_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : PairCountCovered C) : C.graph.chromaticNumber = n := by
  classical
  let K := sharedSupports C
  let P := K.filter fun A => A.card = 2
  let H := K.filter fun A => 3 ≤ A.card
  obtain ⟨hn, pcap, hcap⟩ := covered
  change P.card ≤ n at pcap
  change H.card ≤ n at hcap
  by_cases short : P.card ≠ n
  · apply sparse_few_pairs_chromaticNumber C
    exact ⟨Or.inr ⟨hn, by change P.card + 1 ≤ n; omega⟩,hcap⟩
  have count : P.card = n := not_not.mp short
  by_cases hasB : ∃ B ∈ H, ∀ e ∈ P, (e ∩ B).Nonempty
  · obtain ⟨B,hB,hitB⟩ := hasB
    by_cases another : ∃ D ∈ H, B ≠ D ∧ ∀ e ∈ P, (e ∩ D).Nonempty
    · obtain ⟨D,hD,bd,hitD⟩ := another
      exact two_transversal_chromaticNumber C ⟨hcap,B,hB,D,hD,bd,fun e he => ⟨hitB e he,hitD e he⟩⟩
    · have unique (D) (hD : D ∈ H) (db : D ≠ B) : ∃ e ∈ P, Disjoint e D := by
        by_contra! denied
        exact another ⟨D,hD,db.symm,fun e he => not_disjoint_iff_nonempty_inter.mp (denied e he)⟩
      apply configuration_of_support_family C
      intro _ ranks linear
      have whole : P ∪ H = K := pair_heavy_union K ranks
      have lin : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1 := by
        rw [whole]
        exact linear
      have pair : ∀ e ∈ P, e.card = 2 := fun _ h => (mem_filter.mp h).2
      have large : ∀ A ∈ H, 3 ≤ A.card := fun _ h => (mem_filter.mp h).2
      have bip (e) (he : e ∈ P) : (e ∩ B).card = 1 := by
        have diff : e ≠ B := by
          intro eqn
          have small := pair e he
          rw [eqn] at small
          have big := large B hB
          omega
        have up := lin e (mem_union_left _ he) B (mem_union_right _ hB) diff
        have lo := card_pos.mpr (hitB e he)
        omega
      obtain ⟨c,inj⟩ := exists_heavy_injection H hcap ⟨0,by omega⟩
      obtain ⟨a,ha,b,hb,ne,apart,k,hk⟩ := W64.PairPalette.one_blocker_shared_color
        P H c B hB pair large lin inj bip count.ge
      obtain ⟨d,_,good⟩ := W64.PairPalette.color_one_blocker_of_repeat P H hn count pair large lin c inj
        hB hitB unique ha hb ne apart (mem_inter.mp hk).1 (mem_inter.mp hk).2
      rw [whole] at good
      exact ⟨fun A => d A.val, fun A D ad => good A.val A.property D.val D.property
        (fun h => ad (Subtype.ext h))⟩
  · apply sparse_matching_chromaticNumber C
    refine ⟨hn,hcap,Or.inr ⟨count,?_⟩⟩
    intro D hD
    by_contra! denied
    exact hasB ⟨D,hD,fun e he => not_disjoint_iff_nonempty_inter.mp (denied e he)⟩

end Erdos19Packing
