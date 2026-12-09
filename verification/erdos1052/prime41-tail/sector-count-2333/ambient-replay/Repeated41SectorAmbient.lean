module
prelude
public import Repeated41SectorCount
import Init.Data.Nat.Mod
import Init.Data.Int.Pow
import Init.Data.AC
import Init.Data.List.Perm
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Prod
import Init.RCases
import Init.Omega

@[expose] public section
namespace Repeated41SectorAmbient
open Repeated41ForestSplit Repeated41SectorCount

def support (P : List Nat) (tag : Nat → Option Nat) (i : Nat) : List Nat :=
  P.filter (fun q => decide (tag q = some i))

theorem mem_support {q i : Nat} {P : List Nat} {tag : Nat → Option Nat} :
    q ∈ support P tag i ↔ q ∈ P ∧ tag q = some i := by simp [support]

private theorem supports_nodup (P ids : List Nat) (tag : Nat → Option Nat)
    (vertices : P.Nodup) (indices : ids.Nodup) :
    (ids.flatMap (support P tag)).Nodup := by
  induction ids with
  | nil => exact .nil
  | cons i ids ih =>
    have ⟨fresh,rest⟩ := List.nodup_cons.mp indices
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.filter _ vertices,ih rest,?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨j,hj,hp'⟩ := List.mem_flatMap.mp hq
    have same : i=j := Option.some.inj ((mem_support.mp hp).2.symm.trans (mem_support.mp hp').2)
    subst j
    exact fresh hj

private theorem retained {P ids : List Nat} {tag : Nat → Option Nat}
    (vertices : P.Nodup) (indices : ids.Nodup) (known : core10 ⊆ P)
    (clear : ∀ i ∈ ids, touches tag i = false) :
    ∃ tail : List Nat, P.Perm ((core10 ++ ids.flatMap (support P tag)) ++ tail) := by
  let Q := core10 ++ ids.flatMap (support P tag)
  have sub : Q ⊆ P := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact known h
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      exact (mem_support.mp hi).1
  have uq : Q.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨by decide,supports_nodup P ids tag vertices indices,?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp hq
    have yes : touches tag i = true :=
      List.any_eq_true.mpr ⟨p,hp,decide_eq_true (mem_support.mp hi').2⟩
    simp [clear i hi] at yes
  let take := fun p => decide (p∈Q)
  have same (p) : p∈P.filter take ↔ p∈Q := by
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro h
      exact List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩
  have nd : (P.filter take).Nodup := List.Pairwise.filter _ vertices
  have perm : (P.filter take).Perm Q := by
    apply List.perm_iff_count.mpr
    intro p
    rw [nd.count,uq.count]
    simp only [same]
  exact ⟨_, (List.filter_append_perm take P).symm.trans (perm.append_right _)⟩

private theorem split_num (xs : List Nat) (s : Nat → List Nat) :
    num (xs.flatMap s) = (xs.map (fun i => num (s i))).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change num (s i ++ xs.flatMap s) = num (s i) * (xs.map (fun j => num (s j))).prod
    have append (l r : List Nat) : num (l++r)=num l*num r := by simp [num]
    rw [append,ih]

private theorem split_den (xs : List Nat) (s : Nat → List Nat) :
    (xs.flatMap s).prod = (xs.map (fun i => (s i).prod)).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (s i ++ xs.flatMap s).prod = (s i).prod * (xs.map (fun j => (s j).prod)).prod
    rw [List.prod_append_nat,ih]

private theorem ordinary_cap {P : List Nat} {a e : Nat}
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    num P < 2*P.prod := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  have lt : 2^a*41^e < (2^a+1)*(41^e+1) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos)
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have bound := Nat.mul_lt_mul_of_pos_right lt (num_pos P)
  rw [balance,Nat.pow_succ] at bound
  apply Nat.lt_of_mul_lt_mul_left (a:=2^a*41^e)
  calc
    _ < 2^a*2*41^e*P.prod := bound
    _ = _ := by ac_rfl

/-- The exact global Euler balance gives one strict cap for the ten forced
primes together with every selected unanchored sector. Disjointness follows
from the label function, even when the retained supports have different sizes. -/
theorem joint_euler {P ids : List Nat} {tag : Nat → Option Nat} {a e : Nat}
    (vertices : P.Nodup) (positive : ∀ p ∈ P, 0<p) (indices : ids.Nodup)
    (known : core10 ⊆ P) (clear : ∀ i ∈ ids, touches tag i = false)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    num core10 * (ids.map (fun i => num (support P tag i))).prod <
      2*core10.prod * (ids.map (fun i => (support P tag i).prod)).prod := by
  obtain ⟨tail,perm⟩ := retained vertices indices known clear
  let Q := core10 ++ ids.flatMap (support P tag)
  have pq : 0<Q.prod := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro p hp
    exact positive p (perm.mem_iff.mpr (List.mem_append_left tail hp)))
  have weak : num Q * P.prod ≤ num P * Q.prod := subratio perm
  have cap := Nat.mul_lt_mul_of_pos_right (ordinary_cap balance) pq
  have q : num Q < 2*Q.prod := Nat.lt_of_mul_lt_mul_right (a:=P.prod) (by
    calc
      _ ≤ num P * Q.prod := weak
      _ < (2*P.prod)*Q.prod := cap
      _ = _ := by ac_rfl)
  have top : num Q = num core10 * num (ids.flatMap (support P tag)) := by
    simp [Q,num]
  rw [top,split_num] at q
  simpa only [Q,List.prod_append_nat,split_den,Nat.mul_assoc] using q

/-- The residual ordinary Euler ratio bound after retaining the ten primes,
with the rational allowance paid once across the complete sector family. -/
theorem joint_rational_cap {P ids : List Nat} {tag : Nat → Option Nat} {a e : Nat}
    (vertices : P.Nodup) (positive : ∀ p ∈ P, 0<p) (indices : ids.Nodup)
    (known : core10 ⊆ P) (clear : ∀ i ∈ ids, touches tag i = false)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    18128 * (ids.map (fun i => num (support P tag i))).prod <
      18129 * (ids.map (fun i => (support P tag i).prod)).prod := by
  have cap := joint_euler vertices positive indices known clear balance
  have k : 18128*(2*core10.prod) ≤ 18129*num core10 := by decide +kernel
  let U := (ids.map (fun i => num (support P tag i))).prod
  let V := (ids.map (fun i => (support P tag i).prod)).prod
  have h := Nat.mul_lt_mul_of_pos_left cap (by decide : 0<18128)
  have j := Nat.mul_le_mul_right (ids.map (fun i => (support P tag i).prod)).prod k
  change 18128 * U < 18129 * V
  apply Nat.lt_of_mul_lt_mul_left (a:=num core10)
  calc
    _ = 18128*(num core10*U) := by ac_rfl
    _ < 18128*(2*core10.prod*V) := h
    _ = (18128*(2*core10.prod))*V := by ac_rfl
    _ ≤ (18129*num core10)*V := j
    _ = _ := by ac_rfl

/-- Every unanchored physical label satisfies the common residual allowance.
The doubled index and its odd companion cannot collide. -/
theorem unanchored_rational_cap {P rs : List Nat} {tag : Nat → Option Nat} {a e : Nat}
    (vertices : P.Nodup) (positive : ∀ p ∈ P, 0<p) (indices : rs.Nodup)
    (known : core10 ⊆ P)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    let ids := (allIds rs).filter (fun i => !(touches tag i))
    18128 * (ids.map (fun i => num (support P tag i))).prod <
      18129 * (ids.map (fun i => (support P tag i).prod)).prod := by
  have even : (noFiveIds rs).Nodup := List.pairwise_map.mpr (indices.imp (by
    intro x y h eq
    apply h
    change 2*x=2*y at eq
    omega))
  have odd : (rs.map (fun x => 2*x+1)).Nodup := List.pairwise_map.mpr (indices.imp (by
    intro x y h eq
    apply h
    change 2*x+1=2*y+1 at eq
    omega))
  have allNd : (allIds rs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨even,odd,?_⟩
    intro p hp q hq eq
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hp
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hq
    change 2*x=p at hx
    change 2*y+1=q at hy
    omega
  exact joint_rational_cap vertices positive (List.Pairwise.filter _ allNd) known
    (fun i hi => by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hi).2) balance

end Repeated41SectorAmbient
#print axioms Repeated41SectorAmbient.joint_euler
#print axioms Repeated41SectorAmbient.joint_rational_cap
#print axioms Repeated41SectorAmbient.unanchored_rational_cap
