/- SPDX-License-Identifier: Apache-2.0 -/
import W19NeighborhoodGrids

/-! Ordered principal columns guarded by finite tuples of vertices. All
coordinates of the countable guard sequence are deleted from every column. -/
namespace W19FiniteGuardGrid
open Ordinal Set W19OmegaRows W19BlockResidual W19NeighborhoodGrids
noncomputable section

def common {V : Type} (g : SimpleGraph V) (S : Set V) {k : ℕ} (c : Fin k → V) :
    Set V := {y | y ∈ S ∧ ∀ t, g.Adj (c t) y}

def Rich {V : Type} [LinearOrder V] [WellFoundedLT V] (g : SimpleGraph V)
    (S : Set V) (k : ℕ) (a : Ordinal.{0}) : Prop :=
  ∃ c : Fin k ↪ V, (∀ t, c t ∈ S) ∧ a < typeLT (common g S c)

def Law (k : ℕ) : Prop :=
  ∀ {V : Type} [LinearOrder V] [WellFoundedLT V] (g : SimpleGraph V) (S : Set V),
    target ≤ typeLT S → (∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) →
    ∀ a < target, Rich g S k a

theorem increasing_guards (k : ℕ) (previous : Law k) (g : SimpleGraph Carrier)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target) (need : ℕ → ℕ) :
    ∃ c : ℕ → Fin k ↪ Carrier, (∀ t, StrictMono (fun i => c i t)) ∧
      ∀ i, rank (need i) ≤ typeLT (common g univ (c i)) := by
  classical
  have : Nonempty Carrier := ⟨row 0 0⟩
  have : NoMaxOrder Carrier := by
    apply isSuccPrelimit_type_lt_iff.mp
    rw [carrier_type]
    exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit
  have total : typeLT (univ : Set Carrier) = target :=
    (OrderIso.Set.univ (α := Carrier)).ordinalType_congr.trans carrier_type
  have pick (i : ℕ) (z : Carrier) :
      ∃ c : Fin k ↪ Carrier, (∀ t, z < c t) ∧ rank (need i) ≤ typeLT (common g univ c) := by
    let S := (univ : Set Carrier) \ Set.Iic z
    have full : typeLT S = target := W19NeighborhoodPruning.delete_small carrier_type _ total _
      ((W19NeighborhoodPruning.bounded_prefix_small z).trans_eq carrier_type)
    obtain ⟨c,after,large⟩ := previous g S full.ge (fun I _ => noFull I) _
      (rank_lt_target (need i))
    let incl (v : common g S c) : common g univ c := ⟨v.val,mem_univ _,v.property.2⟩
    exact ⟨c,fun t => lt_of_not_ge (after t).2,large.le.trans
      (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h))⟩
  choose chooseGuard after cap using pick
  have top (i : ℕ) (z : Carrier) : ∃ b, ∀ t, chooseGuard i z t ≤ b := by
    obtain ⟨b,hb⟩ := (Set.finite_range (chooseGuard i z)).bddAbove
    exact ⟨b,fun t => hb (mem_range_self t)⟩
  choose bound high using top
  let cuts : ℕ → Carrier := Nat.rec (row 0 0) bound
  let c (i : ℕ) := chooseGuard i (cuts i)
  refine ⟨c,?_,fun i => cap i (cuts i)⟩
  intro t
  apply strictMono_nat_of_lt_succ
  intro i
  exact (high i (cuts i) t).trans_lt (after (i+1) (cuts (i+1)) t)

structure Grid (g : SimpleGraph Carrier) (k m : ℕ) where
  center : ℕ → Fin k ↪ Carrier
  point : Carrier → (rank m).ToType → Carrier
  strict : ∀ i, StrictMono (point i)
  linked : ∀ i x t, g.Adj (center (height i) t) (point i x)
  off : ∀ i x j t, point i x ≠ center j t
  ordered : ∀ n (a b : Nest ℕ n), a < b → ∀ x y, point (row n a) x < point (row n b) y

theorem build (k m : ℕ) (previous : Law k) (wide : ω < rank m) (g : SimpleGraph Carrier)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target) :
    Nonempty (Grid g k m) := by
  classical
  let X := (rank m).ToType
  have hX : typeLT X = rank m := type_toType _
  obtain ⟨c,asc,large⟩ := increasing_guards k previous g noFull (fun i => max m i + 1)
  let C (t : Fin k) := range (fun i => c i t)
  have thin (t : Fin k) : typeLT (C t) = ω :=
    ((asc t).orderIso _).ordinalType_congr.symm.trans type_nat_lt
  have place (i : ℕ) : ∃ e : Nest ℕ i ×ₗ X → Carrier, StrictMono e ∧
      ∀ p t, g.Adj (c i t) (e p) := by
    let P := Nest ℕ i ×ₗ X
    let a : ((· < ·) : P → P → Prop) ≃r Prod.Lex ((· < ·) : Nest ℕ i → _ → Prop)
      ((· < ·) : X → _ → Prop) := ⟨ofLex,Iff.rfl⟩
    have order : typeLT P = rank m * rank i := by
      rw [a.ordinalType_congr,type_prod_lex,hX,level_type]
    have fits : typeLT P ≤ typeLT (common g univ (c i)) := order.le.trans
      (((isPrincipal_mul_omega0_opow_opow _) (rank_inc (Nat.lt_succ_of_le (le_max_left m i)))
        (rank_inc (Nat.lt_succ_of_le (le_max_right m i)))).le.trans (large i))
    obtain ⟨e⟩ := type_le_iff'.mp fits
    exact ⟨fun p => (e p).val,fun _ _ h => e.map_rel_iff.mpr h,fun p => (e p).property.2⟩
  choose e mono linked using place
  let p (i : Carrier) (x : X) := e (height i) (toLex ((ofLex i).2,x))
  have inc (i : Carrier) : StrictMono (p i) := fun _ _ h =>
    mono _ (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))
  have trim (i : Carrier) : ∃ f : X → X, StrictMono f ∧ ∀ x t, p i (f x) ∉ C t := by
    obtain ⟨f,hm,avoid⟩ := W19UniformRanks.avoidFinite (p i) (inc i) hX C
      (fun t => (thin t).trans_lt wide) Finset.univ
    exact ⟨f,hm,fun x t => avoid x t (Finset.mem_univ _)⟩
  choose f hm misses using trim
  refine ⟨⟨c,fun i x => p i (f i x),fun i => (inc i).comp (hm i),
    fun i x => linked _ _,?_,?_⟩⟩
  · intro i x j t eq
    exact misses i x t ⟨j,eq.symm⟩
  · intro n a b hab x y
    exact mono n (Prod.Lex.lt_iff.mpr (Or.inl hab))
end
end W19FiniteGuardGrid
