import C4NoFourFiveOrder

/-! Order bounds and disjoint pentagons after deleting a set of vertices. -/

namespace Erdos159Research

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u}

/-- Apply the four- and five-cycle bound on the induced subgraph on a finite carrier. -/
theorem no_pentagon_induce_finset_order_bound (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained (G.induce (S : Set V)))
    (hα : ∀ I : Finset V, I ⊆ S → G.IsIndepSet I → I.card ≤ a) :
    S.card ≤ a * (Nat.sqrt (2*a-1) + 2) := by
  classical
  let H := G.induce (S : Set V)
  have h4H : ¬ (cycleGraph 4).IsContained H :=
    fun hc => h4 (hc.trans (Copy.induce G (S : Set V)).isContained)
  have hαH (K : Finset (S : Set V)) (hK : H.IsIndepSet K) : K.card ≤ a := by
    let f : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hKS : K.map f ⊆ S := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
      exact z.property
    have hi : G.IsIndepSet (K.map f : Finset V) := by
      intro x hx y hy hxy hadj
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
      exact hK hz hw (fun h => hxy (congrArg f h)) hadj
    simpa only [Finset.card_map] using hα _ hKS hi
  have h := no_four_five_finset_order_bound H Finset.univ a h4H h5 (fun K _ => hαH K)
  simpa using h

/-- A pentagon-free remainder costs at most the number of deleted vertices. -/
theorem pentagon_deletion_finset_order_bound [DecidableEq V] (G : SimpleGraph V)
    (S T : Finset V) (a : ℕ) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained (G.induce ((S \ T : Finset V) : Set V)))
    (hα : ∀ I : Finset V, I ⊆ S → G.IsIndepSet I → I.card ≤ a) :
    S.card ≤ T.card + a * (Nat.sqrt (2*a-1) + 2) := by
  have hR := no_pentagon_induce_finset_order_bound G (S \ T) a h4 h5
    (fun I hI hi => hα I (hI.trans Finset.sdiff_subset) hi)
  have hsplit : S.card ≤ (S \ T).card + T.card := Finset.card_le_card_sdiff_add_card
  omega

/-- Any vertex set meeting every pentagon yields an explicit bound on the order. -/
theorem pentagon_hitting_set_order_bound [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hhit : ∀ f : Copy (cycleGraph 5) G, ∃ i, f i ∈ T) :
    Fintype.card V ≤ T.card + G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) := by
  classical
  let R := (Finset.univ : Finset V) \ T
  have h5 : ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) := by
    rintro ⟨f⟩
    obtain ⟨i, hi⟩ := hhit ((Copy.induce G (R : Set V)).comp f)
    have hr : (f i).val ∈ R := (f i).property
    exact (Finset.mem_sdiff.mp hr).2 hi
  have h := pentagon_deletion_finset_order_bound G Finset.univ T G.indepNum h4 h5
    (fun I _ hi => hi.card_le_indepNum)
  simpa only [Finset.card_univ] using h

/-- Above the deletion threshold, an actual pentagon avoids every specified vertex. -/
theorem exists_pentagon_avoiding_finset [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (horder : T.card + G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) < Fintype.card V) :
    ∃ f : Copy (cycleGraph 5) G, ∀ i, f i ∉ T := by
  classical
  by_contra! h
  exact (Nat.not_lt_of_ge (pentagon_hitting_set_order_bound G T h4 h)) horder

/-- A given family of k pentagons can be extended by one disjoint from the entire family. -/
theorem exists_pentagon_disjoint_from_family [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (F : Fin k → Copy (cycleGraph 5) G) (h4 : ¬ (cycleGraph 4).IsContained G)
    (horder : k*5 + G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) < Fintype.card V) :
    ∃ f : Copy (cycleGraph 5) G, ∀ j i t, f i ≠ F j t := by
  classical
  let T := (Finset.univ : Finset (Fin k × Fin 5)).image (fun p => F p.1 p.2)
  have ht : T.card ≤ k*5 := by
    have h : T.card ≤ (Finset.univ : Finset (Fin k × Fin 5)).card := Finset.card_image_le
    simpa using h
  obtain ⟨f, hf⟩ := exists_pentagon_avoiding_finset G T h4 (by omega)
  refine ⟨f, ?_⟩
  intro j i t heq
  exact hf i (Finset.mem_image.mpr ⟨(j,t), Finset.mem_univ _, heq.symm⟩)

end Erdos159Research
