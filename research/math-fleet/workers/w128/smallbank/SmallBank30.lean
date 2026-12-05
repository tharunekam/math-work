import SmallBank25
import SmallAnchor26
import SmallAnchor29

namespace FourTermInterval.SmallBank

open AffineCover

/-- Every listed cap is valid for all progression-free selectors at that length. -/
theorem sound30 : BankSound rows30 := by
  intro n b mem
  rw [rows30_split, List.mem_append] at mem
  rcases mem with earlier | mem
  · exact sound25 n b earlier
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fun _ h => Certified26.upper26 h
  · exact Endpoint.longer (n := 26) (b := 15) (fun _ h => Certified26.upper26 h) 1
  · exact Endpoint.longer (n := 26) (b := 15) (fun _ h => Certified26.upper26 h) 2
  · exact fun _ h => Certified29.upper29 h
  · exact previous 30 18 (by decide)

/-- The listed caps are attained and therefore give the exact maxima. -/
theorem exact30 {n b : Nat} (row : (n,b) ∈ rows30) :
    Endpoint.Upper n b ∧ ∃ s : Nat → Bool, Free s n ∧ count s 0 n = b :=
  ⟨sound30 n b row, attained30 row⟩

#print axioms sound30
#print axioms exact30

end FourTermInterval.SmallBank
