module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Nat.Range
public import Init.Data.Int.Basic
public import Init.Omega

@[expose] public section
namespace Erdos41.QuinticScanBudget

noncomputable def combine (op : Int → Int → Int) (xs ys : List Int) : List Int :=
  xs.flatMap fun x => ys.map (op x)

private theorem combine_length (op : Int → Int → Int) (xs ys : List Int) :
    (combine op xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    change ((ys.map (op x)) ++ combine op xs ys).length = (xs.length+1)*ys.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Ordered witness list for 3F-2F. Repeated sites are harmless: its
length still bounds the number of distinct charged integers. -/
noncomputable def forbidden (F : List Int) : List Int :=
  combine (· - ·) (combine (· - ·)
    (combine (· + ·) (combine (· + ·) F F) F) F) F

theorem forbidden_length (F : List Int) : (forbidden F).length=F.length^5 := by
  simp [forbidden, combine_length, Nat.pow_succ, Nat.mul_assoc]

theorem forbidden_mem (F : List Int) {a b c d e : Int} (ha : a∈F) (hb : b∈F)
    (hc : c∈F) (hd : d∈F) (he : e∈F) : a+b+c-d-e ∈ forbidden F := by
  have put (op : Int → Int → Int) {x y : Int} {xs ys : List Int}
      (hx : x∈xs) (hy : y∈ys) : op x y∈combine op xs ys :=
    List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  exact put (· - ·) (put (· - ·) (put (· + ·) (put (· + ·) ha hb) hc) hd) he

structure Rejection where
  width : Nat
  witnesses : List Int

private theorem reject_charge (rs : List Rejection) (cost : Nat)
    (localBound : ∀ r∈rs, r.width≤cost*r.witnesses.length) :
    (rs.map Rejection.width).sum ≤ cost*(rs.flatMap Rejection.witnesses).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h := localBound r (by simp)
    have t := ih (fun b hb => localBound b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.mul_add]
    exact Nat.add_le_add h t

structure Epoch where
  size : Nat
  endpoint : Nat

private theorem accept_charge (es : List Epoch) (N : Nat)
    (within : ∀ e∈es, e.endpoint≤N) :
    (es.map (fun e => e.size*e.endpoint^4)).sum ≤ (es.map Epoch.size).sum*N^4 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h := Nat.mul_le_mul_left e.size (Nat.pow_le_pow_left (within e (by simp)) 4)
    have t := ih (fun b hb => within b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add h t

/-- Disjoint rejected windows each charged to permanent 3F-2F sites and
successful block windows of size O(mN⁴) have a total quintic budget. -/
theorem total_scan_budget (F : List Int) (rs : List Rejection) (es : List Epoch)
    (cost scale : Nat)
    (localBound : ∀ r∈rs, r.width≤cost*r.witnesses.length)
    (disjoint : (rs.flatMap Rejection.witnesses).Nodup)
    (realized : rs.flatMap Rejection.witnesses ⊆ forbidden F)
    (within : ∀ e∈es, e.endpoint≤F.length)
    (total : (es.map Epoch.size).sum≤F.length) :
    (rs.map Rejection.width).sum + scale*(es.map (fun e => e.size*e.endpoint^4)).sum
      ≤ (cost+scale)*F.length^5 := by
  have witnesses := disjoint.length_le_of_subset realized
  rw [forbidden_length] at witnesses
  have bad := Nat.le_trans (reject_charge rs cost localBound)
    (Nat.mul_le_mul_left cost witnesses)
  have good := Nat.le_trans (accept_charge es F.length within)
    (Nat.mul_le_mul_right (F.length^4) total)
  rw [Nat.mul_comm F.length (F.length^4),← Nat.pow_succ] at good
  rw [Nat.add_mul]
  exact Nat.add_le_add bad (Nat.mul_le_mul_left scale good)

end Erdos41.QuinticScanBudget
#print axioms Erdos41.QuinticScanBudget.forbidden_length
#print axioms Erdos41.QuinticScanBudget.forbidden_mem
#print axioms Erdos41.QuinticScanBudget.total_scan_budget
