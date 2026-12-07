module
prelude
public import HomogeneousSign

@[expose] public section
namespace Erdos41.HomogeneousAlgebra
open HomogeneousSign

def padMany (p : List Int) : Nat → List Int
  | 0 => p
  | k+1 => padMany p k ++ [0]

theorem padMany_length (p : List Int) (k : Nat) : (padMany p k).length=p.length+k := by
  induction k with
  | zero => simp [padMany]
  | succ k ih => simp [padMany,ih,Nat.add_assoc]

theorem padMany_value (p : List Int) (k : Nat) (x y : Int) :
    value (padMany p k) x y=y^k*value p x y := by
  induction k with
  | zero => simp [padMany]
  | succ k ih =>
    rw [padMany,pad,ih,Int.pow_succ]
    ac_rfl

/-- Ordinary polynomial multiplication in homogeneous coordinates. -/
def product : List Int → List Int → List Int
  | [], _ => []
  | [a], q => q.map (fun b => a*b)
  | a::b::u, q =>
      plus (padMany (q.map (fun c => a*c)) (b::u).length) (0::product (b::u) q)

theorem product_length (p q : List Int) (hp : p≠[]) (hq : q≠[]) :
    (product p q).length+1=p.length+q.length := by
  induction p with
  | nil => exact False.elim (hp rfl)
  | cons a u ih =>
    cases u with
    | nil => simp [product,Nat.add_comm]
    | cons b u =>
      have short := ih (by simp)
      have sizes : (padMany (q.map (fun c => a*c)) (b::u).length).length =
          (0::product (b::u) q).length := by
        simp only [padMany_length,List.length_map,List.length_cons] at short ⊢
        omega
      rw [product,plus_len _ _ sizes,padMany_length,List.length_map]
      simp only [List.length_cons]
      omega

theorem product_value (p q : List Int) (hq : q≠[]) (x y : Int) :
    value (product p q) x y=value p x y*value q x y := by
  induction p with
  | nil => simp [product,value]
  | cons a u ih =>
    cases u with
    | nil => simp [product,scale,value]
    | cons b u =>
      have short := product_length (b::u) q (by simp) hq
      have sizes : (padMany (q.map (fun c => a*c)) (b::u).length).length =
          (0::product (b::u) q).length := by
        simp only [padMany_length,List.length_map,List.length_cons] at short ⊢
        omega
      rw [product,plus_val _ _ sizes,padMany_value,scale]
      simp only [value,Int.zero_mul,Int.zero_add,ih,Int.add_mul]
      ac_rfl

end Erdos41.HomogeneousAlgebra
#print axioms Erdos41.HomogeneousAlgebra.product_value
