/- SPDX-License-Identifier: Apache-2.0
In every graph in row normal form, the extension obstruction admits
arbitrarily long chains of strictly growing independent physical sets
even when one requires all of them to lie above any given height.
-/
import W19ObstructionChain
namespace W19FiniteObstructions
open Ordinal Set W19OmegaRows W19ObstructionChain
noncomputable section
private theorem strictRank : StrictMono rank :=
  fun _ _ h => ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0)).strictMono (Nat.cast_lt.mpr h)

theorem arbitrarily_late (g : SimpleGraph Carrier)
    (rows : ∀ x y, height x = height y → ¬g.Adj x y) (limit lower : ℕ) :
    ∃ r ≥ lower, ∃ s : Fin (limit+1) → Stage g,
      (∀ i, (s i).n = i.val ∧ typeLT (s i).points = rank i.val ∧
        ∀ x ∈ (s i).points, height x = r) ∧
      ∀ i j, i < j → Extends (s j) (s i) ∧ (s i).points ⊂ (s j).points := by
  classical
  obtain ⟨r,hr,hbig⟩ : ∃ r : ℕ, lower ≤ r ∧ limit < r :=
    ⟨max lower limit+1,(le_max_left _ _).trans (Nat.le_succ _),Nat.lt_succ_of_le (le_max_right _ _)⟩
  have pick (i : Fin (limit+1)) := Ordinal.typein_surj ((· < ·) : Nest ℕ r → Nest ℕ r → Prop)
    (show rank i.val < typeLT (Nest ℕ r) from
      (strictRank (i.isLt.trans_le hbig)).trans_eq (level_type r).symm)
  choose z hz using pick
  have inc : StrictMono z := fun i j hij => (Ordinal.typein_lt_typein _).mp
    (by rw [hz,hz]; exact strictRank hij)
  let pts (i : Fin (limit+1)) := (row r) '' Set.Iio (z i)
  have zero (i : Fin (limit+1)) (x : Carrier) (h : x ∈ pts i) : height x = r := by
    obtain ⟨_,_,rfl⟩ := h
    rfl
  have size (i : Fin (limit+1)) : typeLT (pts i) = rank i.val := by
    let e := OrderEmbedding.ofStrictMono _ (row_mono r)
    have h := ((e.strictMono.strictMonoOn (Set.Iio (z i))).orderIso).ordinalType_congr
    exact h.symm.trans ((Ordinal.type_Iio_lt _).trans (hz i))
  let state (i : Fin (limit+1)) : Stage g :=
    { n := i.val, points := pts i, mass := (size i).ge
      indep := by intro x hx y hy _; exact rows x y ((zero _ _ hx).trans (zero _ _ hy).symm)
      bounded := ⟨r+1,fun x hx => (zero _ _ hx).trans_lt (Nat.lt_succ_self r)⟩ }
  refine ⟨r,hr,state,fun i => ⟨rfl,size i,zero i⟩,?_⟩
  intro i j hij
  have sub : pts i ⊆ pts j := Set.image_mono (Set.Iio_subset_Iio (inc hij).le)
  refine ⟨⟨hij,sub⟩,Set.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩⟩
  intro eq
  exact (strictRank hij).ne ((size i).symm.trans ((congrArg (fun T : Set Carrier => typeLT T) eq).trans (size j)))
end
end W19FiniteObstructions
