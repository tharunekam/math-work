import ClassifierHall
import MaskSeed

/-!
A conservative extension of the saved checker: legacy certificate proofs
can be used unchanged beside the new Hall and radius-four certificates.
Session sess-20261210-0059-a615.
-/
namespace Cage70.Checker
open Erdos64Cage35

def liftCertificate : Cert → HallCert
  | .deadPoint x => .deadPoint x
  | .deadLine x => .deadLine x
  | .model w => .model w
  | .split p l yes no => .split p l (liftCertificate yes) (liftCertificate no)
  | .symSplit p l s yes no => .symSplit p l s (liftCertificate yes) (liftCertificate no)

theorem checkHall_liftCertificate (b c : Models) (cert : Cert) (ap al fp fl : ℕ) :
    checkHall b c (liftCertificate cert) ap al fp fl = check b c cert ap al fp fl := by
  induction cert generalizing ap al fp fl with
  | deadPoint x => rfl
  | deadLine x => rfl
  | model w => rfl
  | split p l yes no ihy ihn =>
      exact congrArg₂ Bool.and (congrArg (Bool.and _) (ihy _ _ _ _)) (ihn _ _ _ _)
  | symSplit p l s yes no ihy ihn =>
      exact congrArg₂ Bool.and (congrArg (Bool.and _) (ihy _ _ _ _)) (ihn _ _ _ _)

theorem checkFromHall_liftCertificate (b c : Models) (cert : Cert)
    (edges absent : List (ℕ × ℕ)) :
    checkFromHall b c (liftCertificate cert) edges absent = checkFrom b c cert edges absent := by
  unfold checkFromHall checkFrom
  exact checkHall_liftCertificate b c cert _ _ _ _

theorem classify_mask_hall {R : Lab → Lab → Bool} {b c : Models} (mask : ℕ)
    (h : ValidInc 35 R) (ht : HasTree 35 R)
    (hm : tailBlock R = maskBit mask) (cert : HallCert)
    (ok : checkFromHall b c cert (seed mask true) (seed mask false) = true) : Supports b c R := by
  have edge (i j : Fin 4) : R (excessIndex i) (excessIndex j) = maskBit mask i j :=
    congrFun (congrFun hm i) j
  apply checkFromHall_sound h ht (seed mask true) (seed mask false) _ _ ok
  · intro e he
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp he
    have hb := (List.mem_filter.mp hij).2
    have ev : maskBit mask i j = true := by simpa using hb
    exact ⟨(excessIndex i).isLt, (excessIndex j).isLt, (edge i j).trans ev⟩
  · intro e he
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp he
    have hb := (List.mem_filter.mp hij).2
    have ev : maskBit mask i j = false := by simpa using hb
    exact ⟨(excessIndex i).isLt, (excessIndex j).isLt,
      Or.inr (by change 31 ≤ 31 + i.val; omega),
      Or.inr (by change 31 ≤ 31 + j.val; omega), (edge i j).trans ev⟩

theorem hall_certificate_of_legacy {b c : Models} (mask : ℕ) (cert : Cert)
    (checked : checkFrom b c cert (seed mask true) (seed mask false) = true) :
    ∃ hallCert : HallCert,
      checkFromHall b c hallCert (seed mask true) (seed mask false) = true := by
  exact ⟨liftCertificate cert, (checkFromHall_liftCertificate b c cert _ _).trans checked⟩

end Cage70.Checker
#print axioms Cage70.Checker.checkHall_liftCertificate
#print axioms Cage70.Checker.checkFromHall_liftCertificate
#print axioms Cage70.Checker.classify_mask_hall
#print axioms Cage70.Checker.hall_certificate_of_legacy
