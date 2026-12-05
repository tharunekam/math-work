import FleetHelpers.WordArithmetic
import FleetHelpers.WordRelabelCorpus
import FleetHelpers.WordFamilyCheck

namespace FleetHelpers.WordArithmeticBridge
open FleetHelpers.WordRelabelCorpus

theorem bits_eq (xs : List Nat) : WordArithmetic.bits xs = DegreeBitmap.bits xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [WordArithmetic.bits,DegreeBitmap.bits,ih]

theorem check_eq (n b l t w : Nat) :
    WordArithmetic.check n b l t w = WordRelabel.check n b l t w := by
  have h : WordArithmetic.bits = DegreeBitmap.bits := funext bits_eq
  unfold WordArithmetic.check WordArithmetic.cached WordArithmetic.relabeledSignature WordArithmetic.signature
  rw [h]
  rfl

theorem family_eq (n b t w : Nat) :
    WordArithmetic.familyCheck n b t w = WordRelabel.familyCheck n b t w := by
  have h : WordArithmetic.bits = DegreeBitmap.bits := funext bits_eq
  unfold WordArithmetic.familyCheck WordArithmetic.cached WordArithmetic.relabeledSignature WordArithmetic.signature
  rw [h]
  rfl

theorem accepted {n : Nat} {r : Entry}
    (h : WordArithmetic.check n r.base r.link r.target r.word = true) : accepts n r = true := by
  simpa only [accepts,check_eq] using h

theorem nil (n : Nat) : Verified n [] := by
  intro r hr
  exact (List.not_mem_nil hr).elim

theorem cons {n : Nat} {r : Entry} {rs : List Entry} (h : accepts n r = true)
    (tail : Verified n rs) : Verified n (r :: rs) := by
  intro t ht
  rcases List.mem_cons.mp ht with same | later
  · exact same ▸ h
  · exact tail t later

end FleetHelpers.WordArithmeticBridge
