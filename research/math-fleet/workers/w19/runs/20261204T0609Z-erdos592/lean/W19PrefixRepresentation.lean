/- SPDX-License-Identifier: Apache-2.0
Every countable ordinal is realized as the lexicographic order on the
actual finite leaf paths of a well-founded natural-branching tree.
-/
import W19PrefixAssembly
import W19NaturalSplitter
namespace W19PrefixRepresentation
open Ordinal Cardinal W19PrefixTree W19PrefixAssembly W19NaturalSplitter

theorem represents (a : Ordinal.{0}) (ha : a.card ≤ ℵ₀) : ∃ t : Tree, typeLT (Leaf t)=a := by
  classical
  revert ha
  refine (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop)).induction (C := fun v : Ordinal.{0} => v.card ≤ ℵ₀ → ∃ t : Tree, typeLT (Leaf t) = v) a ?_
  intro a ih ha
  by_cases hz : a=0
  · exact ⟨.empty,hz ▸ W19PrefixTree.type_empty⟩
  by_cases ho : a=1
  · exact ⟨.leaf,ho ▸ W19PrefixTree.type_leaf⟩
  have pos : 0 < a := pos_iff_ne_zero.mpr hz
  have one : 1 ≤ a := by
    simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_of_lt pos
  have big : 1<a := lt_of_le_of_ne one (Ne.symm ho)
  let A := a.ToType
  have : Countable A := Cardinal.mk_le_aleph0_iff.mp (by simpa [A] using ha)
  have hA : typeLT A=a := Ordinal.type_toType a
  obtain ⟨q,hq,hfiber⟩ := split A (by rw [hA]; exact big)
  have smallerTree (i : ℕ) : ∃ t : Tree, typeLT (Leaf t)=typeLT {x : A | q x=i} := by
    have lt := (hfiber i).trans_eq hA
    exact ih _ lt ((Ordinal.card_le_card lt.le).trans ha)
  choose f hf using smallerTree
  exact ⟨.node f,(assemble q hq f hf).trans hA⟩
end W19PrefixRepresentation
