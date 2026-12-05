import SingerBoundary
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Averaging translates of a cyclic Sidon set over an interval of natural marks. -/

open scoped BigOperators

namespace W38.SingerWindows

/-- Each offset occurs in exactly |S| translated windows. Restricting each
window to [1,L] gives an ordinary Sidon subset of that interval. -/
theorem cyclic_window_lower {G : Type*} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] (S : Finset G) (hs : IsSidon (S : Set G))
    (L : ℕ) (hL : L ≤ Nat.card G) :
    S.card * L ≤ Nat.card G * Finset.maxSidonSubsetCard (Finset.Icc 1 L) := by
  classical
  let v := Nat.card G
  have hpos : 0 < v := Nat.card_pos
  let : NeZero v := ⟨hpos.ne'⟩
  let e : ZMod v ≃+ G := zmodAddCyclicAddEquiv (G := G) inferInstance
  let B : ℕ → Finset G := fun i => S.image (fun x => x - e (i : ZMod v))
  let A : G → Finset ℕ := fun t => (Finset.Icc 1 L).filter (fun i => t ∈ B i)

  have htranslate (t : G) : IsSidon {z : ZMod v | t + e z ∈ S} := by
    intro a ha c hc b hb d hd h
    have he : (t + e a) + (t + e b) = (t + e c) + (t + e d) := by
      calc
        _ = (t + t) + e (a + b) := by rw [map_add]; ac_rfl
        _ = (t + t) + e (c + d) := by rw [h]
        _ = _ := by rw [map_add]; ac_rfl
    rcases hs _ ha _ hc _ hb _ hd he with hp | hp
    · exact Or.inl ⟨e.injective (add_left_cancel hp.1), e.injective (add_left_cancel hp.2)⟩
    · exact Or.inr ⟨e.injective (add_left_cancel hp.1), e.injective (add_left_cancel hp.2)⟩

  have hwindow (t : G) : (A t).card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 L) := by
    have hsub : A t ⊆ Finset.Icc 1 L := Finset.filter_subset _ _
    have hsid : IsSidon (A t : Set ℕ) := by
      apply Set.IsSidon.subset (W38.SingerBoundary.closed_period_isSidon (htranslate t))
      intro i hi
      obtain ⟨hiL, hiB⟩ := Finset.mem_filter.mp (show i ∈ A t from hi)
      obtain ⟨x, hx, hxt⟩ := Finset.mem_image.mp (show t ∈ B i from hiB)
      refine ⟨(Finset.mem_Icc.mp hiL).2.trans hL, ?_⟩
      change t + e (i : ZMod v) ∈ S
      rw [← hxt]
      simpa using hx
    unfold Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsid⟩)

  have hcolumn (i : ℕ) : (∑ t : G, if t ∈ B i then 1 else 0) = S.card := by
    calc
      _ = (B i).card :=
        (Finset.card_eq_sum_ite (s := B i) (t := Finset.univ) (Finset.subset_univ _)).symm
      _ = S.card := by
        apply Finset.card_image_of_injective S
        intro a b h
        have heq : a - e (i : ZMod v) = b - e (i : ZMod v) := h
        simpa only [sub_add_cancel] using congrArg (fun z : G => z + e (i : ZMod v)) heq

  calc
    S.card * L = ∑ _i ∈ Finset.Icc 1 L, S.card := by simp [Nat.mul_comm]
    _ = ∑ i ∈ Finset.Icc 1 L, ∑ t : G, if t ∈ B i then 1 else 0 := by simp_rw [hcolumn]
    _ = ∑ t : G, ∑ i ∈ Finset.Icc 1 L, if t ∈ B i then 1 else 0 := Finset.sum_comm
    _ = ∑ t : G, (A t).card := by
      apply Finset.sum_congr rfl
      intro t _
      exact (Finset.card_filter (fun i => t ∈ B i) (Finset.Icc 1 L)).symm
    _ ≤ ∑ _t : G, Finset.maxSidonSubsetCard (Finset.Icc 1 L) :=
      Finset.sum_le_sum (fun t _ => hwindow t)
    _ = Nat.card G * Finset.maxSidonSubsetCard (Finset.Icc 1 L) := by
      simp [Nat.card_eq_fintype_card]

end W38.SingerWindows
