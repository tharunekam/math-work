prelude
import WitegHiddenGeometric
import Init.Data.List.Erase
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Range
import Init.Data.AC
import Init.Omega

namespace WitegHiddenBoxes
open WitegHiddenGeometric WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

abbrev Index := Nat × Nat × Nat

def weight (r s : Rat) (x : Index) := (1/2:Rat)^x.1 * r^x.2.1 * s^x.2.2

def val (w z : Nat) (x : Index) := 2^(x.1+1) * (w^x.2.1 * z^x.2.2)
def omitted (K I : Nat) (x : Index) : Prop := 0<x.2.2 ∨ I<x.2.1 ∨ K≤x.1

def sumBy {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x+sumBy f xs

theorem sum_append {α : Type} (f : α → Rat) (xs ys : List α) :
    sumBy f (xs++ys)=sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append,sumBy,ih,Rat.add_assoc]

theorem sum_map {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    sumBy f (xs.map g)=sumBy (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sumBy,ih]

theorem sum_flat {α β : Type} (f : β → Rat) (g : α → List β) (xs : List α) :
    sumBy f (xs.flatMap g)=sumBy (fun x => sumBy f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,sum_append,ih,sumBy]

theorem sum_scale {α : Type} (f : α → Rat) (xs : List α) (c : Rat) :
    sumBy (fun x => c*f x) xs = c*sumBy f xs := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons x xs ih => simp only [sumBy,ih,Rat.mul_add]

theorem range_geom (r : Rat) (n : Nat) : sumBy (fun j => r^j) (List.range n)=geom r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,sum_append,ih]; simp only [sumBy,Rat.add_zero,geom]

def box (o : Index) (a b c : Nat) : List Index :=
  (List.range a).flatMap fun k => (List.range b).flatMap fun i =>
    (List.range c).map fun j => (o.1+k,o.2.1+i,o.2.2+j)

theorem mem_box {o x : Index} {a b c : Nat}
    (hk : o.1 ≤ x.1 ∧ x.1 < o.1+a) (hi : o.2.1 ≤ x.2.1 ∧ x.2.1 < o.2.1+b)
    (hj : o.2.2 ≤ x.2.2 ∧ x.2.2 < o.2.2+c) : x ∈ box o a b c := by
  apply List.mem_flatMap.mpr
  refine ⟨x.1-o.1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨x.2.1-o.2.1,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨x.2.2-o.2.2,List.mem_range.mpr (by omega),Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩

theorem weight_box (r s : Rat) (o : Index) (a b c : Nat) :
    sumBy (weight r s) (box o a b c)=weight r s o * geom (1/2) a * geom r b * geom s c := by
  have term (k i j : Nat) : weight r s (o.1+k,o.2.1+i,o.2.2+j) =
      (weight r s o*(1/2:Rat)^k*r^i)*s^j := by
    simp only [weight,pow_add]; ac_rfl
  have layer (k : Nat) : sumBy (fun i => weight r s o * (1/2:Rat)^k * r^i * geom s c)
      (List.range b) = (weight r s o * geom s c * (1/2:Rat)^k) * geom r b := by
    have re (i : Nat) : weight r s o * (1/2:Rat)^k * r^i * geom s c =
        (weight r s o * geom s c * (1/2:Rat)^k)*r^i := by ac_rfl
    simp only [re,sum_scale,range_geom]
  have re (k : Nat) : weight r s o*geom s c*(1/2:Rat)^k*geom r b =
      (weight r s o*geom s c*geom r b)*(1/2:Rat)^k := by ac_rfl
  simp only [box,sum_flat,sum_map,term,sum_scale,range_geom,layer,re]
  ac_rfl

def boxes (K I n : Nat) := box (0,0,1) n n n ++ box (0,I+1,0) n n 1 ++ box (K,0,0) n (I+1) 1

theorem covers {x : Index} {K I n : Nat} (limit : x.1<n ∧ x.2.1<n ∧ x.2.2<n)
    (out : omitted K I x) : x∈boxes K I n := by
  by_cases j : 0<x.2.2
  · apply List.mem_append_left
    apply List.mem_append_left
    apply mem_box <;> dsimp <;> omega
  by_cases i : I<x.2.1
  · apply List.mem_append_left
    apply List.mem_append_right
    apply mem_box <;> dsimp <;> omega
  have k : K ≤ x.1 := by rcases out with h|h|h <;> omega
  apply List.mem_append_right
  apply mem_box <;> dsimp <;> omega

/-- The box list covers every relevant exponent index, with its exact
weighted rational sum bounded independent of the box sizes. -/
theorem boxes_le {r s : Rat} (r0 : 0≤r) (r1 : r<1) (s0 : 0≤s) (s1 : s<1) (K I n : Nat) :
    sumBy (weight r s) (boxes K I n) ≤ budget K I r s := by
  rw [boxes,sum_append,sum_append,weight_box,weight_box,weight_box]
  simp only [weight,Rat.pow_zero,Rat.pow_one,Rat.one_mul,Rat.mul_one,
    show geom s 1=1 by simp only [geom,Rat.pow_zero,Rat.zero_add]]
  have left (x y t u : Rat) : x*y*t*u = y*t*(x*u) := by ac_rfl
  have mid (x y t : Rat) : x*y*t = y*(x*t) := by ac_rfl
  rw [left s,mid (r^(I+1))]
  exact three_strips r0 r1 s0 s1 I K n n n n n n

#print axioms weight_box
#print axioms boxes_le
end WitegHiddenBoxes
