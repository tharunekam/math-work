import LatticeDirections
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos132.LatticeDirections

open Finset
open scoped Classical

private def side (s : Option ℚ) : Bool :=
  match s with
  | none => false
  | some k => decide (0≤k)

private theorem fold_and_side_injective : Function.Injective (fun s => (fold s,side s)) := by
  intro s t eq
  have same := congrArg Prod.fst eq
  have signs := congrArg Prod.snd eq
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some y => simp [fold] at same
  | some x =>
    cases t with
    | none => simp [fold] at same
    | some y =>
      have roots : |x|=|y| := Option.some.inj (show some |x|=some |y| from same)
      have flag : decide (0≤x)=decide (0≤y) := signs
      by_cases px : 0≤x
      · have py : 0≤y := of_decide_eq_true (flag.symm.trans (decide_eq_true px))
        exact congrArg some ((abs_of_nonneg px).symm.trans (roots.trans (abs_of_nonneg py)))
      · have py : ¬0≤y := by
          intro hy
          have yes : decide (0≤x)=true := flag.trans (decide_eq_true hy)
          exact px (of_decide_eq_true yes)
        apply congrArg some
        rw [abs_of_neg (lt_of_not_ge px),abs_of_neg (lt_of_not_ge py)] at roots
        exact neg_inj.mp roots

theorem card_le_twice_fold (D : Finset (Option ℚ)) : D.card ≤ 2*(D.image fold).card := by
  classical
  let tag := fun s => (fold s,side s)
  have maps : D.image tag ⊆ (D.image fold) ×ˢ (univ : Finset Bool) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_image_of_mem _ hs,mem_univ _⟩
  calc
    _ = (D.image tag).card := (card_image_of_injective D fold_and_side_injective).symm
    _ ≤ ((D.image fold) ×ˢ (univ : Finset Bool)).card := card_le_card maps
    _ = (D.image fold).card*2 := (card_product _ _).trans
      (congrArg (fun t => (D.image fold).card*t) (by decide : (univ : Finset Bool).card=2))
    _ = _ := Nat.mul_comm _ _

theorem dirs_le_twice_folded {α : Type*} (A : Finset α) (site : α → ℤ × ℤ) :
    (dirs A site).card ≤ 2*(folded A site).card :=
  card_le_twice_fold _

end Erdos132.LatticeDirections

#print axioms Erdos132.LatticeDirections.card_le_twice_fold
#print axioms Erdos132.LatticeDirections.dirs_le_twice_folded
