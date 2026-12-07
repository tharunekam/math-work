prelude
import CyclicUnwrap
import ArcOriginFrequency
import LiftedInventory
import Init.Classical

namespace Erdos39.CyclicPrefixSelection
open CyclicPrimitive CyclicRuler ArcOriginSelection

def m : Nat := 1190250034500000

private def Represents (free : List Nat) (d : Nat) (e : Edge) : Prop :=
  e.1 ∈ free ∧ e.2 ∈ free ∧ e.1 ≠ e.2 ∧
    (point e.1-point e.2)%modulus=(d:Int)%modulus

/-- A difference without an ordered representation is assigned an unused dummy rank. -/
private noncomputable def representative (free : List Nat) (d : Nat) : Edge := by
  classical
  exact if h : ∃ e, Represents free d e then Classical.choose h else (period,period)

private theorem representative_unique {free : List Nat} {d : Nat} {e : Edge}
    (hb : ∀ i ∈ free, i<period) (he : Represents free d e) : representative free d=e := by
  classical
  have hex : ∃ e, Represents free d e := ⟨e,he⟩
  rw [representative,dif_pos hex]
  have h := Classical.choose_spec hex
  obtain ⟨h₁,h₂⟩ := oriented_difference (hb _ h.1) (hb _ h.2.1) (hb _ he.1)
    (hb _ he.2.1) h.2.2.1 (h.2.2.2.trans he.2.2.2.symm)
  exact Prod.ext h₁ h₂

private def xcoord (i : Nat) := (point i).toNat

private theorem fits {w u i : Nat} (hu : u<m) (hi : i<period) :
    accepts m (xcoord i) w u = true ↔ offset u i < (w:Int) := by
  have hs : ((xcoord i : Nat):Int)=point i := Int.toNat_of_nonneg (point_bounds hi).1
  have hns : u≤xcoord i + m := by omega
  have hc : (((xcoord i+m-u)%m:Nat):Int)=offset u i := by
    rw [← Int.ofNat_mod_ofNat, Int.ofNat_sub hns, Int.natCast_add, hs]
    change (point i+modulus-(u:Int))%modulus=(point i-(u:Int))%modulus
    rw [show point i+modulus-(u:Int)=(point i-(u:Int))+modulus by omega,
      Int.add_emod_right]
  change decide ((xcoord i+m-u)%m<w)=true ↔ _
  rw [decide_eq_true_iff]
  omega

private def row (vs : List Nat) (nd : vs.Nodup) (w u : Nat) : Arc :=
  ⟨u,vs.filter (fun i => accepts m (xcoord i) w u),
   List.Nodup.sublist List.filter_sublist nd, []⟩

private theorem in_origins {i n : Nat} : i∈originList n ↔ i<n := by
  induction n with
  | zero => simp [originList]
  | succ n ih => simp only [originList,List.mem_cons,ih]; omega

private theorem arc_average (vs : List Nat) (nd : vs.Nodup) (hb : ∀ i∈vs,i<period)
    (w : Nat) (hw : w≤m) :
    ∃ u, u<m ∧ (vs.length*w+m-1)/m ≤ (row vs nd w u).eligible.length := by
  let mk := row vs nd w
  let rows := (originList m).map mk
  let acceptsRank := fun u i => accepts m (xcoord i) w u
  have hlen : rows.length=m := by simp [rows,originList_length]
  have hfreq (i : Nat) (hi : i∈vs) : (rows.filter (fun a => acceptsRank a.origin i)).length=w := by
    have hnonneg := (point_bounds (hb i hi)).1
    have h := (point_bounds (hb i hi)).2
    change point i<(m:Int) at h
    exact exact_origin_frequency _ _ _ (show xcoord i<m from by unfold xcoord; omega) hw mk (fun _ => rfl)
  have he (a : Arc) (ha : a∈rows) : a.eligible=vs.filter (acceptsRank a.origin) := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    rfl
  obtain ⟨a,ha,hsize⟩ := finite_origin_mean rows vs acceptsRank m w (by decide) hlen he hfreq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact ⟨u,in_origins.mp hu,hsize⟩

structure Block (free bad : List Nat) (w k : Nat) where
  origin : Nat
  ranks : List Nat
  origin_lt : origin<m
  distinct : ranks.Nodup
  size : ranks.length=k
  subset : ∀ i∈ranks, i∈free
  inside : ∀ i∈ranks, 0≤offset origin i ∧ offset origin i<(w:Int)
  avoids : ∀ i∈ranks, ∀ j∈ranks, i≠j → ∀ d∈bad, offset origin i-offset origin j≠(d:Int)

/-- Allocate an actual subset in a single shifted arc and reserve precisely its ranks. -/
theorem select (free bad : List Nat) (nd : free.Nodup) (hb : ∀ i∈free, i<period)
    (w k : Nat) (hw : w≤m) (hk : k≤(w*(free.length-bad.length)+m-1)/m) :
    ∃ b : Block free bad w k, ∃ rest : List Nat, rest.Nodup ∧ rest.length+k=free.length ∧
      ∀ x, x∈rest ↔ x∈free ∧ x∉b.ranks := by
  let edges := bad.map (representative free)
  let vs := prune free edges
  have vsub (i : Nat) (hi : i∈vs) := prune_subset edges hi
  have vnd : vs.Nodup := prune_nodup edges nd
  have vbound (i : Nat) (hi : i∈vs) := hb i (vsub i hi)
  have hcost : free.length-bad.length≤vs.length := by
    have h := prune_cost free edges
    change free.length≤vs.length+edges.length at h
    simpa [edges] using (show free.length-edges.length≤vs.length by omega)
  obtain ⟨u,hu,hlen⟩ := arc_average vs vnd vbound w hw
  let a := row vs vnd w u
  let chosen := a.eligible.take k
  have hmul : w*(free.length-bad.length)≤vs.length*w := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right w hcost
  have hle : k≤a.eligible.length := Nat.le_trans hk (Nat.le_trans
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hmul m) 1)) hlen)
  have hsize : chosen.length=k := by simp [chosen,List.length_take,Nat.min_eq_left hle]
  have cnd : chosen.Nodup := List.Nodup.sublist (List.take_sublist _ _) a.distinct
  have hit (i : Nat) (hi : i∈chosen) : i∈vs ∧ accepts m (xcoord i) w u=true :=
    List.mem_filter.mp (List.mem_of_mem_take hi)
  have csub (i : Nat) (hi : i∈chosen) := vsub i (hit i hi).1
  let b : Block free bad w k := {
    origin := u, ranks := chosen, origin_lt := hu, distinct := cnd, size := hsize,
    subset := csub, inside := fun i hi => ⟨(offset_bounds _ _).1,
      (fits hu (hb i (csub i hi))).mp (hit i hi).2⟩,
    avoids := by
      intro i hi j hj hne d hd heq
      have he : Represents free d (i,j) := ⟨csub i hi,csub j hj,hne,by
        rw [← offset_difference u i j, heq]⟩
      have e_in : (i,j)∈edges := List.mem_map.mpr ⟨d,hd,representative_unique hb he⟩
      exact prune_independent edges nd _ e_in ⟨(hit i hi).1,(hit j hj).1⟩ }
  obtain ⟨rnd,rlen,rmem⟩ := LiftedInventory.drop_spec free chosen nd cnd csub
  exact ⟨b,LiftedInventory.dropClasses free chosen,rnd,by omega,rmem⟩

end Erdos39.CyclicPrefixSelection
