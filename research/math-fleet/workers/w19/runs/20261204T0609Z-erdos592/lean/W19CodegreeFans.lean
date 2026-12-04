/- SPDX-License-Identifier: Apache-2.0 -/
import W19PentagonObstruction

/-! A finite multiplicity refinement of simultaneous two-edge paths. One
full set of centers works for every finite requested multiplicity. -/
namespace W19CodegreeFans
open Ordinal Set W19OmegaRows W19BlockResidual W19PentagonObstruction

private theorem step_mono (n : ℕ) : rank n < rank (n+1) :=
  ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono
    (Nat.cast_lt.mpr (Nat.lt_succ_self n))

/-- Partition part of a single large neighborhood into any prescribed
finite number of disjoint sets of the preceding rank. -/
theorem disjoint_blocks (N : Set Carrier) (n k : ℕ) (large : rank (n+1) ≤ typeLT N) :
    ∃ B : Fin k → Set Carrier, (∀ i, B i ⊆ N) ∧ (∀ i, rank n ≤ typeLT (B i)) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  let X := (rank n).ToType
  let P := Fin k ×ₗ X
  let e : ((· < ·) : P → P → Prop) ≃r Prod.Lex ((· < ·) : Fin k → _ → Prop)
    ((· < ·) : X → _ → Prop) := ⟨ofLex,Iff.rfl⟩
  have order : typeLT P = rank n * (k : Ordinal.{0}) := by
    rw [e.ordinalType_congr,type_prod_lex,type_fin]
    exact congrArg (· * (k : Ordinal.{0})) (type_toType _)
  have long : (k : Ordinal.{0}) < rank (n+1) := by
    have zero : rank 0 = ω := by simp [rank]
    have hzero : rank 0 ≤ rank n :=
      ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).monotone
        (Nat.cast_le.mpr (Nat.zero_le n))
    exact (natCast_lt_omega0 k).trans_le ((zero ▸ hzero).trans (step_mono n).le)
  have fits : typeLT P ≤ typeLT N := order.le.trans
    (((isPrincipal_mul_omega0_opow_opow _) (step_mono n) long).le.trans large)
  obtain ⟨u⟩ := type_le_iff'.mp fits
  let pt (i : Fin k) (x : X) : Carrier := (u (toLex (i,x))).val
  let B (i : Fin k) := Set.range (pt i)
  refine ⟨B,?_,?_,?_⟩
  · rintro i _ ⟨x,rfl⟩
    exact (u (toLex (i,x))).property
  · intro i
    let inc (x : X) : B i := ⟨pt i x,⟨x,rfl⟩⟩
    exact (type_toType _).ge.trans (W19NeighborhoodPruning.monoBound inc
      (fun _ _ h => u.map_rel_iff.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))))
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    have same := u.injective (Subtype.ext eq)
    exact ne (congrArg (fun p : P => (ofLex p).1) same).symm

abbrev Common (g : SimpleGraph Carrier) (S : Set Carrier) (v y : Carrier) :=
  {z : Carrier | z ∈ S ∧ g.Adj v z ∧ g.Adj z y}

/-- At every center in W, for every finite k, a full set of other
vertices shares k distinct neighbors with that center, all inside S. -/
theorem dense_fans (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ W ⊆ S, typeLT W = target ∧ ∀ v ∈ W, ∀ k : ℕ,
      ∀ U ⊆ W, typeLT U = target → ∃ T ⊆ U, typeLT T = target ∧ v ∉ T ∧ ∀ y ∈ T, Nonempty (Fin k ↪ Common g S v y) := by
  classical
  obtain ⟨R,hRS,hR,n,stop⟩ := localize g S hS noFull
  let W := R \ (R \ high g R (n+1))
  have hW := W19NeighborhoodPruning.delete_small carrier_type R hR _
    (low_small g R (n+1) (fun I hi => noFull I (hi.trans hRS)))
  refine ⟨W,fun _ h => hRS h.1,hW,?_⟩
  intro v hv k U hUW hU
  have large : rank (n+1) ≤ typeLT (Neighbors g R v) := by
    by_contra hn
    exact hv.2 ⟨hv.1,fun hg => hn hg.2⟩
  obtain ⟨B,hB,hm,disj⟩ := disjoint_blocks _ n k large
  have hbad (i : Fin k) : typeLT (residual g R (B i)) < target :=
    stop (B i) ((hB i).trans inter_subset_left) (fun _ hx _ hy hn =>
      g.isIndepSet_neighborSet_of_triangleFree tri v (hB i hx).2 (hB i hy).2 hn) (hm i)
  have single : typeLT ({v} : Set Carrier) < target := by
    have one : typeLT ({v} : Set Carrier) = 1 := by simp [type_fintype]
    exact one ▸ (one_lt_opow.mpr ⟨one_lt_omega0,opow_ne_zero _ omega0_ne_zero⟩)
  let Q := U \ {v}
  have hQ : typeLT Q = target := W19NeighborhoodPruning.delete_small carrier_type U hU _ single
  obtain ⟨f,hf,avoid⟩ := W19UniformRanks.avoidFinite (fun x : Q => x.val)
    (fun _ _ h => h) hQ (fun i : Fin k => residual g R (B i)) hbad Finset.univ
  let T := range (fun q : Q => (f q).val)
  have hT : typeLT T = target := by
    refine le_antisymm ((type_set_le _).trans_eq carrier_type) (hQ.ge.trans ?_)
    exact W19NeighborhoodPruning.monoBound
      (fun x : Q => (⟨(f x).val,⟨x,rfl⟩⟩ : T)) (fun _ _ h => hf h)
  refine ⟨T,?_,hT,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact (f q).property.1
  · rintro ⟨q,eq⟩
    exact (f q).property.2 (Set.mem_singleton_iff.mpr eq)
  · rintro _ ⟨q,rfl⟩
    have pick (i : Fin k) : ∃ z ∈ B i, g.Adj z (f q).val := by
      by_contra! no
      exact avoid q i (Finset.mem_univ _) ⟨(hUW (f q).property.1).1,no⟩
    choose z hz adj using pick
    refine ⟨⟨fun i => ⟨z i,hRS (hB i (hz i)).1,(hB i (hz i)).2,adj i⟩,?_⟩⟩
    intro i j eq
    by_contra ne
    have heq : z i = z j := congrArg Subtype.val eq
    exact Set.disjoint_left.mp (disj i j ne) (hz i) (heq ▸ hz j)

/-- In particular each center has full-order sets of opponents with any
prescribed finite number of common neighbors. -/
theorem cofinal_fans (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ W ⊆ S, typeLT W = target ∧ ∀ v ∈ W, ∀ k : ℕ,
      ∃ T ⊆ S, typeLT T = target ∧ v ∉ T ∧ ∀ y ∈ T, Nonempty (Fin k ↪ Common g S v y) := by
  obtain ⟨W,hWS,hW,allCenters⟩ := dense_fans g tri S hS noFull
  refine ⟨W,hWS,hW,?_⟩
  intro v hv k
  obtain ⟨T,hTW,rest⟩ := allCenters v hv k W Set.Subset.rfl hW
  exact ⟨T,hTW.trans hWS,rest⟩

/-- A center-dependent finite upper bound on common-neighbor counts rules
out a countergraph. No global finite bound across centers is required. -/
theorem independent_of_local_codegree (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (bounded : ∀ v ∈ S, ∃ k : ℕ, ∀ y ∈ S, y ≠ v → IsEmpty (Fin k ↪ Common g S v y)) :
    ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target := by
  by_contra! no
  obtain ⟨W,hWS,hW,fan⟩ := cofinal_fans g tri S hS no
  have point {U : Set Carrier} (h : typeLT U = target) : Nonempty U :=
    (type_ne_zero_iff_nonempty (r := LT.lt)).mp
      (by rw [h]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨v⟩ := point hW
  obtain ⟨k,hk⟩ := bounded v.val (hWS v.property)
  obtain ⟨T,hTS,hT,hv,embed⟩ := fan v.val v.property k
  obtain ⟨y⟩ := point hT
  obtain ⟨e⟩ := embed y.val y.property
  exact (hk y.val (hTS y.property) (fun eq => hv (eq ▸ y.property))).false e
end W19CodegreeFans
