module
prelude
public import IntegerHistogram
public import Init.Data.List.Pairwise
public import Init.Data.Int.Lemmas
public import Init.RCases

@[expose] public section
namespace Erdos41.RainbowIncidenceExpansion
open IntegerHistogram

private theorem congr_total {α : Type} (xs : List α) (f g : α → Int)
    (eq : ∀x∈xs,f x=g x) : total f xs=total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,eq x (.head _),ih (fun y hy => eq y (.tail _ hy))]

private theorem mono_total {α : Type} (xs : List α) (f g : α → Int)
    (le : ∀x∈xs,f x≤g x) : total f xs≤total g xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (le x (.head _)) (ih (fun y hy => le y (.tail _ hy)))

private theorem const_total {α : Type} (xs : List α) (c : Int) :
    total (fun _ => c) xs=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem add_total {α : Type} (xs : List α) (f g : α → Int) :
    total (fun x => f x+g x) xs=total f xs+total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

private theorem mul_total {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    total (fun x => c*f x) xs=c*total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih,Int.mul_add]

private theorem flip {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total (fun x => total (f x) ys) xs=total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [total,const_total]
  | cons x xs ih =>
    change total (f x) ys+total (fun a => total (f a) ys) xs =
      total (fun y => f x y + total (fun a => f a y) xs) ys
    rw [ih,add_total]

private theorem tensor {α : Type} (xs : List α) (f : α → Int) :
    (total f xs)^2=total (fun x => total (fun y => f x*f y) xs) xs := by
  calc
    _ = total (fun x => total f xs*f x) xs := by
      rw [mul_total]
      simp [Int.pow_succ]
    _ = _ := by
      apply congr_total
      intro x _
      rw [mul_total,Int.mul_comm]

def gram {α β : Type} (cols : List β) (hit : α → β → Int) (x y : α) :=
  total (fun t => hit x t*hit y t) cols

theorem square_expansion {α β : Type} (rows : List α) (cols : List β) (hit : α → β → Int) :
    total (fun t => (total (fun x => hit x t) rows)^2) cols =
      total (fun x => total (gram cols hit x) rows) rows := by
  calc
    _ = total (fun t => total (fun x => total (fun y => hit x t*hit y t) rows) rows) cols := by
      apply congr_total
      intro t _
      exact tensor rows _
    _ = total (fun x => total (fun t => total (fun y => hit x t*hit y t) rows) cols) rows :=
      flip cols rows _
    _ = _ := by
      apply congr_total
      intro x _
      exact flip cols rows _

private theorem single_total {α : Type} [DecidableEq α] (x : α) (xs : List α) (c : Int)
    (nd : xs.Nodup) : total (fun y => if x=y then c else 0) xs = if x∈xs then c else 0 := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases Decidable.em (x=y) with eq|ne
    · subst y
      simp [total,ih tail,absent]
    · simp [total,ih tail,ne]

/-- Counting lower bound from equal row masses and bounded off-diagonal overlaps.
The columns can be just the physically attained labels. -/
theorem support {α β : Type} [DecidableEq α] (rows : List α) (cols : List β) (hit : α → β → Int)
    (q m : Int) (nd : rows.Nodup) (row_mass : ∀x∈rows,total (hit x) cols=q)
    (diag : ∀x∈rows,gram cols hit x x≤q)
    (off : ∀x∈rows,∀y∈rows,x≠y → gram cols hit x y≤m) :
    ((rows.length:Int)*q)^2 ≤ (cols.length:Int)*(rows.length*((rows.length:Int)*m+(q-m))) := by
  have mass : total (fun t => total (fun x => hit x t) rows) cols=(rows.length:Int)*q := by
    rw [←flip rows cols hit]
    exact (congr_total rows _ _ row_mass).trans (const_total rows q)
  have each (x : α) (hx : x∈rows) :
      total (gram cols hit x) rows≤(rows.length:Int)*m+(q-m) := by
    calc
      _ ≤ total (fun y => m+(if x=y then q-m else 0)) rows := by
        apply mono_total
        intro y hy
        rcases Decidable.em (x=y) with eq|ne
        · subst y
          have h := diag x hx
          simp
          omega
        · simpa [ne] using off x hx y hy ne
      _ = _ := by rw [add_total,const_total,single_total x rows _ nd,if_pos hx]
  have sq := finite_cauchy (fun t => total (fun x => hit x t) rows) cols
  rw [mass,const_total,square_expansion] at sq
  have upper := mono_total rows _ _ each
  rw [const_total] at upper
  rw [Int.mul_one] at sq
  have hn : (0:Int)≤cols.length := Int.natCast_nonneg _
  exact Int.le_trans sq (Int.mul_le_mul_of_nonneg_left upper hn)

end Erdos41.RainbowIncidenceExpansion
#print axioms Erdos41.RainbowIncidenceExpansion.square_expansion
#print axioms Erdos41.RainbowIncidenceExpansion.support

