/- SPDX-License-Identifier: Apache-2.0 -/
import W19PentagonObstruction

/-! Inside successively larger neighborhoods, reserve all the ordered
columns needed for an independent transversal of cofinal order type.
Every column omits the complete countable increasing list of centers. -/
namespace W19NeighborhoodGrids
open Ordinal Set W19OmegaRows W19PentagonObstruction
noncomputable section

theorem rank_inc : StrictMono rank := fun _ _ h =>
  ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono (Nat.cast_lt.mpr h)

private theorem above {U : Set Carrier} (hU : typeLT U = target) (c : Carrier) :
    ∃ y ∈ U, c < y := by
  by_contra! no
  have : NoMaxOrder Carrier := by
    apply isSuccPrelimit_type_lt_iff.mp
    rw [carrier_type]
    exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit
  let f (x : U) : Set.Iic c := ⟨x.val,no x.val x.property⟩
  have lt := (W19NeighborhoodPruning.monoBound f (fun _ _ h => h)).trans_lt
    (W19NeighborhoodPruning.bounded_prefix_small c)
  rw [hU,carrier_type] at lt
  exact lt_irrefl _ lt

theorem centers (g : SimpleGraph Carrier)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target) (need : ℕ → ℕ) :
    ∃ c : ℕ → Carrier, StrictMono c ∧ ∀ i, rank (need i) ≤ typeLT (g.neighborSet (c i)) := by
  classical
  have total : typeLT (univ : Set Carrier) = target :=
    (OrderIso.Set.univ (α := Carrier)).ordinalType_congr.trans carrier_type
  have pick (i : ℕ) (z : Carrier) : ∃ v > z, rank (need i) ≤ typeLT (g.neighborSet v) := by
    have low := low_small g univ (need i) (fun I _ => noFull I)
    let H := (univ : Set Carrier) \ (univ \ high g univ (need i))
    have full : typeLT H = target := W19NeighborhoodPruning.delete_small carrier_type _ total _ low
    obtain ⟨v,hv,gt⟩ := above full z
    have good : v ∈ high g univ (need i) := by
      by_contra miss
      exact hv.2 ⟨Set.mem_univ v,miss⟩
    let remove (w : Neighbors g univ v) : g.neighborSet v := ⟨w.val,w.property.2⟩
    exact ⟨v,gt,good.2.trans (W19NeighborhoodPruning.monoBound remove (fun _ _ h => h))⟩
  choose choosePoint aboveOld capacity using pick
  let c : ℕ → Carrier := Nat.rec (choosePoint 0 (row 0 0)) (fun i old => choosePoint (i+1) old)
  refine ⟨c,strictMono_nat_of_lt_succ (fun i => aboveOld (i+1) (c i)),?_⟩
  intro i
  cases i with
  | zero => exact capacity 0 (row 0 0)
  | succ i => exact capacity (i+1) (c i)

structure Grid (g : SimpleGraph Carrier) (m : ℕ) where
  center : ℕ → Carrier
  point : Carrier → (rank m).ToType → Carrier
  strict : ∀ i, StrictMono (point i)
  neighbor : ∀ i x, g.Adj (center (height i)) (point i x)
  off : ∀ i x j, point i x ≠ center j
  ordered : ∀ n (a b : Nest ℕ n), a < b → ∀ x y, point (row n a) x < point (row n b) y

theorem build (g : SimpleGraph Carrier) (m : ℕ) (wide : ω < rank m)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target) :
    Nonempty (Grid g m) := by
  classical
  let X := (rank m).ToType
  have hX : typeLT X = rank m := type_toType _
  obtain ⟨c,hc,large⟩ := centers g noFull (fun i => max m i + 1)
  have thin : typeLT (range c) = ω := (hc.orderIso c).ordinalType_congr.symm.trans type_nat_lt
  have place (i : ℕ) : ∃ e : Nest ℕ i ×ₗ X → Carrier, StrictMono e ∧
      ∀ p, g.Adj (c i) (e p) := by
    let P := Nest ℕ i ×ₗ X
    let a : ((· < ·) : P → P → Prop) ≃r Prod.Lex ((· < ·) : Nest ℕ i → _ → Prop)
      ((· < ·) : X → _ → Prop) := ⟨ofLex,Iff.rfl⟩
    have order : typeLT P = rank m * rank i := by
      rw [a.ordinalType_congr,type_prod_lex,hX,level_type]
    have fits : typeLT P ≤ typeLT (g.neighborSet (c i)) := order.le.trans
      (((isPrincipal_mul_omega0_opow_opow _) (rank_inc (Nat.lt_succ_of_le (le_max_left m i)))
        (rank_inc (Nat.lt_succ_of_le (le_max_right m i)))).le.trans (large i))
    obtain ⟨e⟩ := type_le_iff'.mp fits
    exact ⟨fun p => (e p).val,fun _ _ h => e.map_rel_iff.mpr h,fun p => (e p).property⟩
  choose e mono linked using place
  let p (i : Carrier) (x : X) := e (height i) (toLex ((ofLex i).2,x))
  have inc (i : Carrier) : StrictMono (p i) := fun _ _ h =>
    mono _ (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))
  have trim (i : Carrier) : ∃ f : X → X, StrictMono f ∧ ∀ x, p i (f x) ∉ range c := by
    obtain ⟨f,hm,avoid⟩ := W19UniformRanks.avoidFinite (p i) (inc i) hX
      (fun _ : Unit => range c) (fun _ => thin.trans_lt wide) Finset.univ
    exact ⟨f,hm,fun x => avoid x () (Finset.mem_univ _)⟩
  choose f asc misses using trim
  refine ⟨⟨c,fun i x => p i (f i x),fun i => (inc i).comp (asc i),
    fun i x => linked _ _,?_,?_⟩⟩
  · intro i x j eq
    exact misses i x ⟨j,eq.symm⟩
  · intro n a b hab x y
    exact mono n (Prod.Lex.lt_iff.mpr (Or.inl hab))
end
end W19NeighborhoodGrids
