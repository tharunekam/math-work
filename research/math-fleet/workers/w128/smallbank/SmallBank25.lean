import IntervalMonotone
import VerifiedBank
import SmallBankData
import SmallAnchors22

namespace FourTermInterval.SmallBank

open AffineCover

def rows25 : List (Nat × Nat) :=
  [(1, 1), (2, 2), (3, 3), (4, 3), (5, 4),
   (6, 5), (7, 5), (8, 6), (9, 7), (10, 8),
   (11, 8), (12, 8), (13, 9), (14, 9), (15, 10),
   (16, 10), (17, 11), (18, 11), (19, 12), (20, 12),
   (21, 13), (22, 13), (23, 14), (24, 14), (25, 15)]

theorem rows30_split : rows30 = rows25 ++ [(26, 15), (27, 16), (28, 17), (29, 17), (30, 18)] := by decide

theorem previous (n b : Nat) (h : (n,b) ∈ verifiedBank) : Endpoint.Upper n b :=
  verifiedBank_sound n b h

theorem sound25 : BankSound rows25 := by
  intro n b mem
  simp only [rows25, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fun s _ => count_le s 0 1
  · exact fun s _ => count_le s 0 2
  · exact fun s _ => count_le s 0 3
  · exact previous 4 3 (by decide)
  · exact Endpoint.longer (previous 4 3 (by decide)) 1
  · exact Endpoint.longer (previous 4 3 (by decide)) 2
  · exact fun _ h => Certified7.upper7 h
  · exact Endpoint.longer (n := 7) (b := 5) (fun _ h => Certified7.upper7 h) 1
  · exact Endpoint.longer (n := 7) (b := 5) (fun _ h => Certified7.upper7 h) 2
  · exact Endpoint.longer (n := 7) (b := 5) (fun _ h => Certified7.upper7 h) 3
  · exact Endpoint.shorter (by decide : 11 ≤ 12) (previous 12 8 (by decide))
  · exact previous 12 8 (by decide)
  · exact Endpoint.longer (previous 12 8 (by decide)) 1
  · exact fun _ h => Certified14.upper14 h
  · exact Endpoint.longer (n := 14) (b := 9) (fun _ h => Certified14.upper14 h) 1
  · exact fun _ h => Certified16.upper16 h
  · exact Endpoint.longer (n := 16) (b := 10) (fun _ h => Certified16.upper16 h) 1
  · exact previous 18 11 (by decide)
  · exact Endpoint.longer (previous 18 11 (by decide)) 1
  · exact fun _ h => Certified20.upper20 h
  · exact Endpoint.longer (n := 20) (b := 12) (fun _ h => Certified20.upper20 h) 1
  · exact fun _ h => Certified22.upper22 h
  · exact Endpoint.longer (n := 22) (b := 13) (fun _ h => Certified22.upper22 h) 1
  · exact previous 24 14 (by decide)
  · exact Endpoint.longer (previous 24 14 (by decide)) 1

theorem exact25 {n b : Nat} (row : (n,b) ∈ rows25) :
    Endpoint.Upper n b ∧ ∃ s : Nat → Bool, Free s n ∧ count s 0 n = b := by
  have full : (n,b) ∈ rows30 := rows30_split ▸ List.mem_append_left _ row
  exact ⟨sound25 n b row, attained30 full⟩

#print axioms sound25
#print axioms exact25

end FourTermInterval.SmallBank
