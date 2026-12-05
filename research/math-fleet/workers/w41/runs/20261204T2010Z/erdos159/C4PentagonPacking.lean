import C4PentagonDeletion

/-! Greedy packings of vertex-disjoint pentagons with an explicit induced remainder. -/

namespace Erdos159Research

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u}

/-- A finite carrier splits into pairwise disjoint pentagons and a pentagon-free remainder. -/
theorem exists_maximal_pentagon_packing (G : SimpleGraph V) (S : Finset V) :
    ∃ P : List (Copy (cycleGraph 5) G), ∃ R : Finset V,
      P.Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
      (∀ f ∈ P, ∀ i, f i ∈ S) ∧
      (∀ x, x ∈ R ↔ x ∈ S ∧ ∀ f ∈ P, ∀ i, f i ≠ x) ∧
      S.card = R.card + 5 * P.length ∧
      ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) := by
  classical
  by_cases hc : (cycleGraph 5).IsContained (G.induce (S : Set V))
  · obtain ⟨g⟩ := hc
    let f := (Copy.induce G (S : Set V)).comp g
    let C := (Finset.univ : Finset (Fin 5)).map f.toEmbedding
    have hC (x : V) : x ∈ C ↔ ∃ i, f i = x := by
      constructor
      · intro hx
        obtain ⟨i, _, he⟩ := Finset.mem_map.mp hx
        exact ⟨i,he⟩
      · rintro ⟨i, rfl⟩
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hCS : C ⊆ S := by
      intro x hx
      obtain ⟨i, rfl⟩ := (hC x).mp hx
      exact (g i).property
    have hfive : C.card = 5 := by simp [C]
    let U := S \ C
    have split : U.card + 5 = S.card := by
      rw [← hfive]
      exact Finset.card_sdiff_add_card_eq_card hCS
    have smaller : U.card < S.card := by omega
    obtain ⟨P, R, hpair, hloc, hrem, hcount, hfree⟩ := exists_maximal_pentagon_packing G U
    refine ⟨f :: P, R, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_, ?_, ?_, hfree⟩
    · intro w hw i j he
      exact (Finset.mem_sdiff.mp (hloc w hw j)).2 ((hC _).mpr ⟨i, he⟩)
    · intro w hw i
      rcases List.mem_cons.mp hw with he | hwp
      · rw [he]
        exact (g i).property
      · exact (Finset.mem_sdiff.mp (hloc w hwp i)).1
    · intro x
      rw [hrem x]
      constructor
      · rintro ⟨hx, hold⟩
        refine ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩
        intro w hw i
        rcases List.mem_cons.mp hw with he | hwp
        · rw [he]
          intro h
          exact (Finset.mem_sdiff.mp hx).2 ((hC x).mpr ⟨i,h⟩)
        · exact hold w hwp i
      · rintro ⟨hx, havoid⟩
        refine ⟨Finset.mem_sdiff.mpr ⟨hx, ?_⟩, ?_⟩
        · intro hxin
          obtain ⟨i, hi⟩ := (hC x).mp hxin
          exact havoid f (by simp) i hi
        · intro w hw i
          exact havoid w (List.mem_cons_of_mem _ hw) i
    · change S.card = R.card + 5 * (P.length + 1)
      omega
  · exact ⟨[], S, .nil, by simp, by simp, by simp, hc⟩
termination_by S.card
decreasing_by exact smaller

/-- In a four-cycle-free graph a disjoint packing leaves at most the indicated number of vertices. -/
theorem exists_pentagon_packing_with_small_remainder [Fintype V] (G : SimpleGraph V)
    (h4 : ¬ (cycleGraph 4).IsContained G) :
    ∃ P : List (Copy (cycleGraph 5) G), ∃ R : Finset V,
      P.Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
      (∀ x, x ∈ R ↔ ∀ f ∈ P, ∀ i, f i ≠ x) ∧
      ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) ∧
      R.card ≤ G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) ∧
      Fintype.card V = 5 * P.length + R.card := by
  classical
  obtain ⟨P, R, hp, _, hr, hc, hfree⟩ := exists_maximal_pentagon_packing G Finset.univ
  have hbound := no_pentagon_induce_finset_order_bound G R G.indepNum h4 hfree
    (fun I _ hi => hi.card_le_indepNum)
  refine ⟨P, R, hp, ?_, hfree, hbound, ?_⟩
  · intro x
    simpa only [Finset.mem_univ, true_and] using hr x
  · rw [Finset.card_univ] at hc
    omega

end Erdos159Research
