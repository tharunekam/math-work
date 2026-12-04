import DirectImage

namespace CapDP.DirectScale.Keys56
open CapDP.RowMachine CapDP.SymbolicImage

def profile : List RowSpec := [⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨true, none⟩, ⟨true, none⟩]

def child : Children
  | 0, _ => 0
  | n+1, digit =>
    let table : Array (Array Nat) := #[
      #[0, 0, 0, 0],
      #[1, 0, 0, 0],
      #[2, 0, 0, 0],
      #[0, 0, 0, 1],
      #[0, 0, 4, 0],
      #[0, 1, 0, 0],
      #[0, 6, 0, 0],
      #[3, 7, 5, 0],
      #[0, 0, 0, 2],
      #[0, 0, 9, 0],
      #[0, 8, 0, 10],
      #[0, 3, 0, 5],
      #[0, 0, 0, 12],
      #[0, 11, 0, 0],
      #[0, 14, 0, 0],
      #[0, 0, 0, 13],
      #[0, 0, 0, 16],
      #[0, 0, 0, 17],
      #[0, 0, 0, 18],
      #[0, 15, 0, 0],
      #[0, 20, 0, 0],
      #[0, 21, 0, 0],
      #[0, 0, 0, 19],
      #[0, 0, 0, 23],
      #[0, 0, 0, 24],
      #[0, 0, 0, 25],
      #[0, 22, 0, 0],
      #[0, 27, 0, 0],
      #[0, 28, 0, 0],
      #[0, 0, 0, 26],
      #[0, 0, 0, 30],
      #[0, 29, 0, 0],
      #[0, 32, 0, 0],
      #[0, 33, 0, 0],
      #[0, 0, 0, 31],
      #[0, 0, 0, 35],
      #[0, 0, 0, 36],
      #[0, 0, 0, 37],
      #[0, 34, 0, 0],
      #[0, 39, 0, 0],
      #[0, 40, 0, 0]]
    (table[n]!)[digit.val]!

theorem check : CapDP.DirectImage.check child profile 38 41 0 = true := by decide +kernel

theorem inclusion (ins outs : List PairDigit) (digits : List Digit)
    (reads : Reads child 38 ins) (labels : Labels profile ins digits outs)
    (physical : accept (word profile digits)=true) : Reads child 41 outs := by
  exact CapDP.DirectImage.accepted child (fun _ => rfl) profile 38 41 ins outs digits
    check reads labels physical

end CapDP.DirectScale.Keys56
