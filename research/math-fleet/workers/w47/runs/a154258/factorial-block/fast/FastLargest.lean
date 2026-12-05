module

prelude
public import FastPower
public import Init.Data.List.Lemmas

public section
namespace A154258.Block.Lucas.Fast
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem checks2156300264836468365913416771195225882931 :
    check 2156300264836468365913416771195225882931 7 (2156300264836468365913416771195225882931-1) true = true ∧
    ([2, 3, 3, 3, 5, 7986297277172105058938580634056392159] : List Nat).all (fun q => check 2156300264836468365913416771195225882931 7 ((2156300264836468365913416771195225882931-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

end A154258.Block.Lucas.Fast
