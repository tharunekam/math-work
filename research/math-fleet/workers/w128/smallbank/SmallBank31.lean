import SmallBank30
import Compact32

namespace FourTermInterval.SmallBank

open AffineCover

def rows31 : List (Nat × Nat) := rows30 ++ [(31, 18)]

theorem covers31 : rows31.map Prod.fst = List.range' 1 31 := by decide

/-- The length-32 certificate also bounds its 31-position prefix. -/
theorem upper31 : Endpoint.Upper 31 18 :=
  Endpoint.shorter (by decide : 31 ≤ 32) (fun _ h => Compact32.upperBound h)

theorem sound31 : BankSound rows31 := by
  intro n b row
  simp only [rows31, List.mem_append, List.mem_singleton, Prod.mk.injEq] at row
  rcases row with earlier | ⟨rfl,rfl⟩
  · exact sound30 n b earlier
  · exact upper31

/-- Exact four-term-progression-free maxima at every length from 1 through 31. -/
theorem exact31 {n b : Nat} (row : (n,b) ∈ rows31) :
    Endpoint.Upper n b ∧ ∃ s : Nat → Bool, Free s n ∧ count s 0 n = b := by
  simp only [rows31, List.mem_append, List.mem_singleton, Prod.mk.injEq] at row
  rcases row with earlier | ⟨rfl,rfl⟩
  · exact exact30 earlier
  · exact ⟨upper31, attained31⟩

#print axioms upper31
#print axioms sound31
#print axioms exact31

end FourTermInterval.SmallBank
