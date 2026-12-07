import Init

namespace Erdos132.SignedRadix

def horner (b : Int) : List Int → Int
  | [] => 0
  | z :: zs => z+b*horner b zs

/-- A vanishing (possibly signed) radix expansion whose digit magnitudes
are strictly below the radix has only zero digits. -/
theorem digits_zero (b : Int) (xs : List Int)
    (small : ∀ z ∈ xs,z.natAbs<b.natAbs)
    (zero : horner b xs=0) : ∀ z ∈ xs,z=0 := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    change h+b*horner b t=0 at zero
    have hrepr : h = -(b*horner b t) := by omega
    have tail : horner b t=0 := by
      by_cases ne : horner b t=0
      · exact ne
      have tiny := small h (.head _)
      have pos : 0 < (horner b t).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ne)
      have lower := Nat.le_mul_of_pos_right b.natAbs pos
      rw [hrepr,Int.natAbs_neg,Int.natAbs_mul] at tiny
      omega
    have hh : h=0 := by simpa only [tail,Int.mul_zero,Int.add_zero] using zero
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · exact e.trans hh
    · exact ih (fun v hv => small v (.tail _ hv)) tail z e

theorem checked {b : Int} {xs : List Int}
    (small : xs.all (fun z => decide (z.natAbs<b.natAbs))=true)
    (value : horner b xs=0) : xs.all (fun z => z==0)=true := by
  apply List.all_eq_true.mpr
  intro z hz
  have h := digits_zero b xs (fun t ht => of_decide_eq_true (List.all_eq_true.mp small t ht)) value z hz
  simp [h]

end Erdos132.SignedRadix
#print axioms Erdos132.SignedRadix.digits_zero
#print axioms Erdos132.SignedRadix.checked
