import FleetHelpers.NineteenReduction
import FleetHelpers.NineteenMatchingGeometry
import Mathlib.Algebra.BigOperators.Fin

namespace FleetHelpers.NineteenLabels

open Finset FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
open FleetHelpers.MaximumDeletion FleetHelpers.PairDeletionCuts FleetHelpers.NineteenReduction

/-- A numbering of the vertices carries the catalogue mask if every listed
triple is present. Injectivity of the numbering comes from the equivalence. -/
def CarriesMask (K : Finset (Finset (Fin 18))) (π : Equiv.Perm (Fin 18)) (old : Nat) : Prop :=
  ∀ i j w : Fin 18, i < j → containsThird old (i.val,j.val) w.val = true → {π i,π j,π w} ∈ K

def vertex (i : Nat) : Fin 18 := ⟨i%18,Nat.mod_lt _ (by decide)⟩

@[simp] theorem vertex_of_fin (i : Fin 18) : vertex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem raw_pair_mem (i j : Fin 18) (h : i < j) : (i.val,j.val) ∈ pairs := by
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨j.val,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,decide_eq_true h⟩

def bareEdge (p : Pair) : Finset (Fin 18) := {vertex p.1,vertex p.2}
def edge (π : Equiv.Perm (Fin 18)) (p : Pair) := (bareEdge p).map π.toEmbedding
def numLink (π : Equiv.Perm (Fin 18)) (L : Finset (Finset (Fin 18))) (p : Pair) : Bool :=
  decide (edge π p ∈ L)

/-- The 153 increasing pairs give 153 distinct two-element finsets. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem bare_distinct : (pairs.map bareEdge).Nodup := by decide +kernel

private theorem edge_pair (π : Equiv.Perm (Fin 18)) (p : Pair) :
    edge π p = {π (vertex p.1), π (vertex p.2)} := by simp [edge,bareEdge]

theorem link_count (π : Equiv.Perm (Fin 18)) (L : Finset (Finset (Fin 18))) (hu : L.IsUniform 2) :
    (pairs.filter (numLink π L)).length = L.card := by
  let rows := pairs.map (edge π)
  have distinct : rows.Nodup := by
    change (pairs.map (fun p => (bareEdge p).map π.toEmbedding)).Nodup
    rw [← List.map_map]
    exact bare_distinct.map (map_injective _)
  have includes (e : Finset (Fin 18)) (he : e ∈ L) : e ∈ rows := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hu e he)
    have diff : π.symm a ≠ π.symm b := fun z => hab (π.symm.injective z)
    obtain lt | gt := lt_or_gt_of_ne diff
    · exact List.mem_map.mpr ⟨_,raw_pair_mem _ _ lt,by simp [edge_pair]⟩
    · exact List.mem_map.mpr ⟨_,raw_pair_mem _ _ gt,by simp [edge_pair,Finset.pair_comm]⟩
  let active := fun e : Finset (Fin 18) => decide (e ∈ L)
  have selected : (rows.filter active).toFinset = L := by
    ext e
    simp only [List.mem_toFinset,List.mem_filter,active,decide_eq_true_eq]
    exact ⟨And.right,fun he => ⟨includes e he,he⟩⟩
  have lengths : (pairs.filter (numLink π L)).length = (rows.filter active).length := by
    simp [rows,List.filter_map,numLink,active,Function.comp_def]
  rw [lengths,← List.toFinset_card_of_nodup (distinct.filter active),selected]

theorem total_degree (π : Equiv.Perm (Fin 18)) (L : Finset (Finset (Fin 18))) (hu : L.IsUniform 2) :
    ((List.range 18).map (fun i => degree L (π (vertex i)))).sum = L.card*2 := by
  have rangeSet : (List.range 18).toFinset = Finset.range 18 := by decide
  rw [← List.sum_toFinset _ List.nodup_range,rangeSet,Finset.sum_range]
  simp only [vertex_of_fin]
  rw [Equiv.sum_comp π (degree L)]
  simp_rw [degree,card_filter]
  rw [sum_comm,card_eq_sum_ones,sum_mul]
  apply sum_congr rfl
  intro e he
  rw [← card_filter,show (univ.filter fun v : Fin 18 => v ∈ e) = e by ext; simp,hu e he,one_mul]

/-- The coded count of distinct third vertices lower bounds the actual
codegree, even if the family has other triples beyond those in the mask. -/
theorem heavy_joint {K : Finset (Finset (Fin 18))} {π : Equiv.Perm (Fin 18)} {old : Nat}
    (carries : CarriesMask K π old) {p : Pair} (h : heavy old p = true) :
    π (vertex p.1) ≠ π (vertex p.2) ∧ 11 ≤ jointDegree K (π (vertex p.1)) (π (vertex p.2)) := by
  obtain ⟨bounds,large⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hij,hj⟩ := of_decide_eq_true bounds
  have hi := lt_trans hij hj
  have vi : (vertex p.1).val = p.1 := Nat.mod_eq_of_lt hi
  have vj : (vertex p.2).val = p.2 := Nat.mod_eq_of_lt hj
  have sorted : vertex p.1 < vertex p.2 := by change (vertex p.1).val < (vertex p.2).val; rwa [vi,vj]
  refine ⟨fun eq => ne_of_lt sorted (π.injective eq),?_⟩
  let good := ((List.range 18).filter (containsThird old p)).toFinset
  have facts (x : Nat) (hx : x ∈ good) :
      x < 18 ∧ x ≠ p.1 ∧ x ≠ p.2 ∧ containsThird old p x = true := by
    obtain ⟨inRange,bit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨List.mem_range.mp inRange,fun eq => by simp [containsThird,eq] at bit,
      fun eq => by simp [containsThird,eq] at bit,bit⟩
  let label := fun x : Nat => π (vertex x)
  let triple := fun x : Nat => ({label p.1,label p.2,label x} : Finset (Fin 18))
  have inject {x y : Nat} (hx : x < 18) (hy : y < 18) (eq : label x = label y) : x = y := by
    have vals := congrArg Fin.val (π.injective eq)
    exact (Nat.mod_eq_of_lt hx).symm.trans (vals.trans (Nat.mod_eq_of_lt hy))
  have maps : Set.MapsTo triple (good : Set Nat)
      (↑(K.filter fun t => label p.1 ∈ t ∧ label p.2 ∈ t) : Set (Finset (Fin 18))) := by
    intro x hx
    obtain ⟨bound,_,_,bit⟩ := facts x hx
    have vx : (vertex x).val = x := Nat.mod_eq_of_lt bound
    have actual := carries (vertex p.1) (vertex p.2) (vertex x) sorted
    simp only [vi,vj,vx,Prod.mk.eta] at actual
    exact mem_filter.mpr ⟨actual bit,by simp [triple]⟩
  have injOn : (↑good : Set Nat).InjOn triple := by
    intro x hx y hy same
    obtain ⟨xb,xi,xj,_⟩ := facts x hx
    have mem : label x ∈ triple y := same ▸ (show label x ∈ triple x by simp [triple])
    simp only [triple,mem_insert,mem_singleton] at mem
    exact inject xb (facts y hy).1 ((mem.resolve_left (fun eq => xi (inject xb hi eq))).resolve_left
      (fun eq => xj (inject xb hj eq)))
  have bound := card_le_card_of_injOn triple maps injOn
  have card : good.card = ((List.range 18).filter (containsThird old p)).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  exact (of_decide_eq_true large).trans (card ▸ bound)

def NumericBlock (old : Nat) : Prop :=
  ∀ (link : Pair → Bool) (d : Nat → Nat), (pairs.filter link).length = 90 →
    ((List.range 18).map d).sum = 180 →
    (∀ p, heavy old p = true → 20 + (if link p then 1 else 0) ≤ d p.1 + d p.2) → False

theorem blocks_of_mask (K : Finset (Finset (Fin 18))) (π : Equiv.Perm (Fin 18)) (old : Nat)
    (carries : CarriesMask K π old) (numeric : NumericBlock old) : BlocksNinety K := by
  intro L hu size cuts
  apply numeric (numLink π L) (fun i => degree L (π (vertex i)))
    ((link_count π L hu).trans size) (by rw [total_degree π L hu,size])
  intro p hp
  obtain ⟨ne,heavyPair⟩ := heavy_joint carries hp
  simpa [numLink,edge_pair] using cuts _ _ ne heavyPair

end FleetHelpers.NineteenLabels
