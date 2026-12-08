import CyclicPotential
import TenSeams
namespace PentominoCyclicBound
open OMA.S_oeis_a214294
open PentominoTen.Physical
open PentominoSeventeen.Box (horizontal vertical mate)

def cornerNumber (s t : Bool) : Nat := if s then (if t then 2 else 3) else (if t then 1 else 0)

theorem registered_bound {n : Nat} (T : Table) (scale target : Nat) {G : Board n} (pack : IsPacking n G.val)
    (localTest : ∀ s t, check T scale target (width n false) (width n true) (cornerNumber s t)
      (count G s t) (horizontal (width n s) (width n t) (mask pack s t))
      (vertical (width n s) (width n t) (mask pack s t))=true) :
    4*target≤scale*(holes G).card := by
  let h := fun s t => horizontal (width n s) (width n t) (mask pack s t)
  let v := fun s t => vertical (width n s) (width n t) (mask pack s t)
  have A := of_decide_eq_true (localTest false false)
  have B := of_decide_eq_true (localTest false true)
  have C := of_decide_eq_true (localTest true true)
  have D := of_decide_eq_true (localTest true false)
  change target+charge T 0 (v false false)≤scale*count G false false+
    charge T 1 (mate (width n false) (h false false)) at A
  change target+charge T 1 (h false true)≤scale*count G false true+
    charge T 2 (mate (width n true) (v false true)) at B
  change target+charge T 2 (v true true)≤scale*count G true true+
    charge T 3 (mate (width n true) (h true true)) at C
  change target+charge T 3 (h true false)≤scale*count G true false+
    charge T 0 (mate (width n false) (v true false)) at D
  have e₁ : h false true=mate (width n false) (h false false) := horizontal_mates pack false true
  have e₂ : v true true=mate (width n true) (v false true) := vertical_mates pack true true
  have e₃ : h true false=mate (width n true) (h true true) := horizontal_mates pack true false
  have e₄ : v false false=mate (width n false) (v true false) := vertical_mates pack false false
  rw [←e₁] at A
  rw [←e₂] at B
  rw [←e₃] at C
  rw [←e₄] at D
  have lower := total A B C D
  rw [←count_sum G]
  simp only [Nat.mul_add]
  omega

end PentominoCyclicBound
#print axioms PentominoCyclicBound.registered_bound
