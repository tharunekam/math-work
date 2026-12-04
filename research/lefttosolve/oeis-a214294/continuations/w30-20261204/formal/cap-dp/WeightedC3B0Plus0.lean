import WeightedImage
namespace CapDP.WeightedScale.C3B0Plus0
open CapDP.RowMachine CapDP.SymbolicImage CapDP.WeightedImage

def profile : List RowSpec := List.replicate 16 ⟨false,none⟩ ++ List.replicate 2 ⟨true,none⟩

def child : Children
  | 0, _ => 0
  | n+1, d =>
    let table : Array (Array Nat) := #[
      #[0, 0, 0, 0],
      #[1, 0, 0, 0],
      #[2, 0, 0, 0],
      #[3, 0, 0, 0],
      #[0, 0, 1, 0],
      #[0, 0, 0, 2],
      #[6, 0, 0, 0],
      #[7, 0, 0, 4],
      #[0, 8, 0, 0],
      #[0, 0, 5, 0],
      #[0, 0, 0, 10],
      #[0, 0, 0, 11],
      #[0, 0, 0, 12],
      #[0, 9, 0, 13],
      #[0, 0, 0, 14],
      #[0, 0, 0, 15],
      #[0, 0, 0, 16],
      #[0, 0, 0, 17],
      #[0, 0, 0, 18],
      #[0, 0, 0, 19],
      #[0, 0, 0, 20],
      #[0, 0, 0, 21],
      #[0, 0, 0, 22],
      #[0, 0, 0, 23],
      #[0, 0, 0, 24],
      #[0, 0, 25, 0]]
    (table[n]!)[d.val]!

theorem check : direct child profile ⟨26,0,0⟩ 0 = true := by decide +kernel

theorem inclusion (ins outs : List PairDigit) (letters : List Digit)
    (physical : ImagePath profile 0 ins letters outs)
    (charge : 0=cost profile ins letters) (source : Reads child 26 ins) :
    Reads child 0 outs := direct_path child (fun _ => rfl) physical check charge source

end CapDP.WeightedScale.C3B0Plus0
