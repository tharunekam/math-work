module

prelude
public import WindowOverlapCapacity

@[expose] public section
namespace Erdos41.WindowEnergyExpansion
open IntegerHistogram PrimitiveQuarticMass FiniteWindowDuality WindowOverlapCapacity

/-- Cartesian products with repetitions retained. -/
def pairs {α β : Type} (ys : List β) : List α → List (α × β)
  | [] => []
  | x::xs => ys.map (fun y => (x,y)) ++ pairs ys xs

private theorem total_append {α : Type} (xs ys : List α) (f : α → Int) :
    total f (xs++ys)=total f xs+total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append,total,ih]; omega

private theorem total_map {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
    total g (xs.map f)=total (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,total,ih]

theorem total_pairs {α β : Type} (xs : List α) (ys : List β) (f : α × β → Int) :
    total f (pairs ys xs)=total (fun x => total (fun y => f (x,y)) ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pairs,total_append,total_map,ih,total]

theorem times_total {α β : Type} (xs : List α) (ys : List β) (f : α → Int) (g : β → Int) :
    total f xs*total g ys=total (fun x => total (fun y => f x*g y) ys) xs := by
  calc
    _ = total (fun x => f x*total g ys) xs := (total_right xs f _).symm
    _ = _ := by
      apply congrArg (fun h => total h xs)
      funext x
      exact (total_left ys g (f x)).symm

private theorem bool_count {α : Type} (l : List α) (p : α → Bool) :
    total (fun x => if p x then 1 else 0) l=((l.filter p).length:Int) := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => cases h : p x <;> simp [total,List.filter_cons,h,ih,Int.add_comm]

/-- The smoothed squared energy is the exact sum over ordered pairs of
entries of the product weight times the number of common integer centers. -/
theorem expansion {α : Type} (entries : List α) (value weight : α → Int)
    (width : Nat) (centers : List Int) :
    total (fun t => (mass entries value weight width t)^2) centers =
    total (fun p => weight p.1*weight p.2*
      ((hits centers width (value p.1) (value p.2)).length:Int)) (pairs entries entries) := by
  let active (t : Int) (e : α) := if band width (value e) t then weight e else 0
  calc
    _ = total (fun t => total (fun p : α × α => active t p.1*active t p.2)
          (pairs entries entries)) centers := by
      apply congrArg (fun h => total h centers)
      funext t
      rw [total_pairs]
      change (total (active t) entries)^2=_
      rw [Int.pow_succ,Int.pow_one]
      exact times_total entries entries _ _
    _ = total (fun p : α × α => total (fun t => active t p.1*active t p.2) centers)
          (pairs entries entries) := total_flip centers (pairs entries entries) _
    _ = _ := by
      apply congrArg (fun h => total h (pairs entries entries))
      funext p
      have same : (fun t => active t p.1*active t p.2) =
          (fun t => (weight p.1*weight p.2)*
            (if band width (value p.1) t && band width (value p.2) t then 1 else 0)) := by
        funext t
        cases h : band width (value p.1) t <;>
          cases k : band width (value p.2) t <;> simp [active,h,k]
      simp only [same,total_left,bool_count,hits]

/-- Combining a disjoint partition of the ordered records with the primitive
displacement bound and the unconditional bound on the exceptional mass. -/
theorem bounded {α : Type} (entries : List α) (value weight : α → Int) (H : Nat)
    (centers : List Int) (nd : centers.Nodup) (primitiveRows sharedRows : List (α × α))
    (split : (pairs entries entries).Perm (primitiveRows++sharedRows))
    (pos : ∀r : α, 0≤weight r) (C : Int) (capacity : ∀d : Int,
      total (fun p : α × α => if value p.1-value p.2=d then weight p.1*weight p.2 else 0)
        primitiveRows ≤ C) :
    total (fun t => (mass entries value weight H t)^2) centers ≤
      ((H*H:Nat):Int)*C + total (fun p => weight p.1*weight p.2) sharedRows*(H:Int) := by
  let w (p : α × α) := weight p.1*weight p.2
  let x (p : α × α) := value p.1
  let y (p : α × α) := value p.2
  let score (p : α × α) := w p*((hits centers H (x p) (y p)).length:Int)
  have perm_total {β : Type} {u v : List β} (f : β → Int) (perm : u.Perm v) :
      total f u=total f v := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp only [total,ih]
    | swap _ _ _ => simp only [total]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [expansion]
  change total score (pairs entries entries)≤_
  rw [perm_total score split,total_append]
  have a := primitive primitiveRows x y w centers nd H C
    (fun p _ => Int.mul_nonneg (pos p.1) (pos p.2)) capacity
  have b := shared sharedRows x y w centers nd H
    (fun p _ => Int.mul_nonneg (pos p.1) (pos p.2))
  exact Int.add_le_add a b

end Erdos41.WindowEnergyExpansion
#print axioms Erdos41.WindowEnergyExpansion.expansion
#print axioms Erdos41.WindowEnergyExpansion.bounded
