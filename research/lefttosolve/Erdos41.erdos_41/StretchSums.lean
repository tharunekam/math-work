module
prelude
public import WideDyadicHarmonic

@[expose] public section
namespace Erdos41.StretchSums
open CrossingBoxes WideDyadicHarmonic CubicDeletionBox

theorem mono {α : Type} (xs : List α) (f g : α → Nat) (eq : ∀x∈xs,f x≤g x) :
    measure xs f≤measure xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (eq a List.mem_cons_self) (ih (fun x hx => eq x (List.mem_cons_of_mem _ hx)))

theorem add {α : Type} (xs : List α) (f g : α → Nat) :
    measure xs (fun x => f x+g x)=measure xs f+measure xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a+g a)+measure xs (fun x => f x+g x)=(f a+measure xs f)+(g a+measure xs g)
    rw [ih]; omega

theorem append {α : Type} (xs ys : List α) (f : α → Nat) :
    measure (xs++ys) f=measure xs f+measure ys f := by
  simp only [WideDyadicHarmonic.measure,List.map_append,List.sum_append_nat]

theorem map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    measure (xs.map g) f=measure xs (fun x => f (g x)) := by
  simp only [WideDyadicHarmonic.measure,List.map_map,Function.comp_def]

theorem fibers {α β : Type} (xs : List α) (ys : α → List β) (w : α×β → Nat) :
    measure (family xs ys) w=measure xs (fun x => measure (ys x) (fun y => w (x,y))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change measure (((ys a).map (fun y => (a,y)))++family xs ys) w=
      measure (ys a) (fun y => w (a,y))+measure xs (fun x => measure (ys x) (fun y => w (x,y)))
    rw [append,map,ih]

noncomputable def indicator {α : Type} (P : α → Prop) (w : α → Nat) (x : α) : Nat := by
  classical
  exact if P x then w x else 0

theorem filtered {α : Type} (xs : List α) (P : α → Prop) (w : α → Nat) :
    measure xs (indicator P w)=measure (pick P xs) w := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases p : P a
    · change indicator P w a+measure xs (indicator P w)=_
      simp only [indicator,if_pos p,pick,List.filter_cons,decide_eq_true p,if_true]
      change w a+measure xs (indicator P w)=w a+measure (pick P xs) w
      rw [ih]
    · change indicator P w a+measure xs (indicator P w)=_
      simp only [indicator,if_neg p,pick,List.filter_cons,decide_eq_false p,Nat.zero_add]
      exact ih

end Erdos41.StretchSums
#print axioms Erdos41.StretchSums.fibers
#print axioms Erdos41.StretchSums.filtered
