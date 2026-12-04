import SymbolicImage

namespace CapDP.SymbolicControl
open CapDP.RowMachine CapDP.SymbolicImage

private instance localDec (c : Children) (b : Bank) (rs : List RowSpec) (k : Key) :
    Decidable (Local c b rs k) := by
  cases rs <;> unfold Local <;> infer_instance

private def checkedDec (c : Children) (b : Bank) : (rs : List RowSpec) → Decidable (Checked c b rs)
  | [] => by unfold Checked; infer_instance
  | r::rs => by
    letI := checkedDec c b rs
    change Decidable ((∀ k ∈ b (rs.length+1), Local c b (r::rs) k) ∧ Checked c b rs)
    infer_instance

namespace ThreeOutputs

def profile : List RowSpec := [⟨false, some true⟩, ⟨true, none⟩, ⟨true, none⟩]

def child : Children
  | 0, _ => 0
  | n+1, digit =>
    let table : Array (Array Nat) := #[
      #[0, 0, 0, 0],
      #[1, 0, 0, 0],
      #[2, 0, 0, 0],
      #[3, 0, 0, 0],
      #[0, 0, 0, 1],
      #[5, 0, 0, 0],
      #[0, 0, 1, 0],
      #[2, 0, 7, 0],
      #[6, 0, 0, 8]]
    (table[n]!)[digit.val]!

def bank : Bank
  | 0 => {⟨1, 1, 0⟩}
  | 1 => {⟨2, 2, 1⟩, ⟨2, 5, 7⟩, ⟨2, 7, 4⟩}
  | 2 => {⟨3, 6, 57⟩, ⟨3, 8, 9⟩, ⟨3, 8, 36⟩}
  | 3 => {⟨4, 9, 0⟩}
  | _ => ∅

theorem check : Checked child bank profile :=
  @of_decide_eq_true (Checked child bank profile) (checkedDec child bank profile) (by rfl)

theorem inclusion (ins outs : List PairDigit) (digits : List Digit)
    (reads : Reads child 4 ins) (labels : Labels profile ins digits outs)
    (physical : accept (word profile digits)=true) : Reads child 9 outs := by
  exact accepted_group_image child (fun _ => rfl) bank profile 4 9 ins outs digits
    check (by decide +kernel) reads labels physical

end ThreeOutputs

namespace EmptyImage

def profile : List RowSpec := [⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some false⟩, ⟨true, none⟩, ⟨true, none⟩]

def child : Children
  | 0, _ => 0
  | n+1, digit =>
    let table : Array (Array Nat) := #[
      #[0, 0, 0, 0],
      #[1, 0, 0, 0],
      #[2, 0, 0, 0],
      #[3, 0, 0, 0],
      #[4, 0, 0, 0],
      #[5, 0, 0, 0]]
    (table[n]!)[digit.val]!

def bank : Bank
  | 0 => ∅
  | 1 => ∅
  | 2 => ∅
  | 3 => {⟨4, 0, 1⟩, ⟨4, 0, 7⟩, ⟨4, 0, 61⟩}
  | 4 => {⟨5, 0, 9⟩, ⟨5, 0, 36⟩, ⟨5, 0, 57⟩}
  | 5 => {⟨6, 0, 0⟩}
  | _ => ∅

theorem check : Checked child bank profile :=
  @of_decide_eq_true (Checked child bank profile) (checkedDec child bank profile) (by rfl)

theorem inclusion (ins outs : List PairDigit) (digits : List Digit)
    (reads : Reads child 6 ins) (labels : Labels profile ins digits outs)
    (physical : accept (word profile digits)=true) : Reads child 0 outs := by
  exact accepted_group_image child (fun _ => rfl) bank profile 6 0 ins outs digits
    check (by decide +kernel) reads labels physical

end EmptyImage

end CapDP.SymbolicControl
