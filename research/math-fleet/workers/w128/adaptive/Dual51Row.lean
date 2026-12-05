import VerifiedBank

namespace FourTermInterval.AffineCover.Dual51Row

def bank : List (Nat × Nat) := (32,18) :: verifiedBank

private theorem bank_sound (h32 : ∀ s : Nat → Bool, Free s 32 → count s 0 32 ≤ 18) : BankSound bank := by
  intro w b hw s h
  rcases List.mem_cons.mp hw with e | hm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h32 s h
  · exact verifiedBank_sound w b hm s h

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def tree0 : Certificate :=
  (.dual 1024 [⟨0,1,4,3,37⟩, ⟨32,1,4,3,25⟩, ⟨54,1,4,3,22⟩, ⟨86,1,4,3,41⟩, ⟨11,7,4,3,34⟩, ⟨25,7,4,3,7⟩, ⟨43,7,4,3,16⟩, ⟨57,7,4,3,37⟩, ⟨6,9,4,3,37⟩, ⟨24,9,4,3,19⟩, ⟨25,9,4,3,3⟩, ⟨37,9,4,3,2⟩, ⟨38,9,4,3,23⟩, ⟨56,9,4,3,37⟩, ⟨57,9,4,3,2⟩, ⟨4,10,4,3,7⟩, ⟨36,10,4,3,2⟩, ⟨55,10,4,3,10⟩, ⟨0,11,4,3,3⟩, ⟨24,11,4,3,15⟩, ⟨32,11,4,3,16⟩, ⟨0,12,4,3,37⟩, ⟨1,12,4,3,37⟩, ⟨20,12,4,3,3⟩, ⟨33,12,4,3,1⟩, ⟨52,12,4,3,37⟩, ⟨53,12,4,3,37⟩, ⟨0,19,4,3,16⟩, ⟨32,19,4,3,21⟩, ⟨4,20,4,3,30⟩, ⟨5,20,4,3,37⟩, ⟨24,20,4,3,35⟩, ⟨25,20,4,3,30⟩, ⟨25,21,4,3,4⟩, ⟨2,22,4,3,4⟩, ⟨21,22,4,3,3⟩, ⟨0,23,4,3,3⟩, ⟨1,23,4,3,14⟩, ⟨10,23,4,3,37⟩, ⟨19,23,4,3,18⟩, ⟨0,25,4,3,25⟩, ⟨7,25,4,3,37⟩, ⟨14,25,4,3,30⟩, ⟨0,8,12,8,37⟩, ⟨1,8,12,8,37⟩, ⟨0,1,24,14,234⟩, ⟨20,1,24,14,31⟩, ⟨32,1,24,14,129⟩, ⟨33,1,24,14,21⟩, ⟨34,1,24,14,125⟩, ⟨46,1,24,14,31⟩, ⟨64,1,24,14,94⟩, ⟨65,1,24,14,8⟩, ⟨66,1,24,14,331⟩, ⟨0,1,32,18,310⟩, ⟨3,1,32,18,4⟩, ⟨18,1,32,18,3⟩, ⟨26,1,32,18,216⟩, ⟨39,1,32,18,2⟩, ⟨53,1,32,18,3⟩, ⟨55,1,32,18,3⟩, ⟨58,1,32,18,526⟩, ⟨0,2,32,18,320⟩, ⟨1,2,32,18,353⟩, ⟨2,2,32,18,118⟩, ⟨3,2,32,18,85⟩, ⟨25,2,32,18,21⟩, ⟨26,2,32,18,21⟩])

private theorem passed0 : check 90 51 bank tree0 [] [] = true := by decide +kernel

theorem upperBound (h32 : ∀ s : Nat → Bool, Free s 32 → count s 0 32 ≤ 18) {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 51 :=
  upper (bank_sound h32) tree0 passed0 free

#print axioms upperBound

end FourTermInterval.AffineCover.Dual51Row
