import AffineCover
import Verified18
import Certified24
import Certified30

namespace FourTermInterval.AffineCover

def verifiedBank : List (Nat × Nat) := [(4,3), (12,8), (18,11), (24,14), (30,18)]

theorem verifiedBank_sound : BankSound verifiedBank := by
  intro w b hw s h
  simp only [verifiedBank, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
  rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact upper_of_search (by decide +kernel) h
  · exact upper12 h
  · exact upper18 h
  · exact Certified24.upper24 h
  · exact Certified30.upper30 h

end FourTermInterval.AffineCover
