import MathFleet.W406.Optimal383
import MathFleet.W406.ChildCutoffMinima

/-! Every witness for W114's prime-383 state necessarily contains the same
four level-two descendants retained by the 102-state certificate. The two
states with lower prime 1531 have different factor sets and scales. -/
open Finset

namespace MathFleet.W406.Prime383ForcedGrandchildren
open MathFleet.W114

private theorem index (k z : ℕ) (h : 2^k ≤ z+1) : k < (z+1).log2+1 :=
  Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero z)).2 h)

private theorem under487 {l : ℕ} (h : Derives (l+1) 487 0 562949953421312 {13,43,47,127,151,383,487}) :
    Derives l 751 0 9007199254740992 {13,43,127,151,383,487,751} ∧
    Derives l 1531 0 2251799813685248 {13,43,47,127,151,487,1531} := by
  rcases h with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬2*(3^(0+1)*(∏ f∈({13,43,47,127,151,383,487} : Finset ℕ),f)) ≤ 562949953421312) terminal)
  have cutoff := MathFleet.W406.Prime383Children.cutoff_487 row
  have p751 := edges ⟨4,index 4 z (by omega)⟩ ⟨0,by decide⟩ {47} (by decide)
    (show 1 ≤ (4:ℕ) by decide) (show (487:ℕ) < 751 by decide)
    (show 751 < z by omega) (show Nat.Prime 751 by decide +kernel)
    (show 751 ∉ ({23,137,547}:Finset ℕ) by decide)
  have p1531 := edges ⟨2,index 2 z (by omega)⟩ ⟨0,by decide⟩ {383} (by decide)
    (show 1 ≤ (2:ℕ) by decide) (show (487:ℕ) < 1531 by decide)
    (show 1531 < z by omega) (show Nat.Prime 1531 by decide +kernel)
    (show 1531 ∉ ({23,137,547}:Finset ℕ) by decide)
  constructor
  · rw [show ({13,43,127,151,383,487,751} : Finset ℕ) = insert 751 (({13,43,47,127,151,383,487} : Finset ℕ) \ {47}) by decide]
    exact p751
  · rw [show ({13,43,47,127,151,487,1531} : Finset ℕ) = insert 1531 (({13,43,47,127,151,383,487} : Finset ℕ) \ {383}) by decide]
    exact p1531

private theorem under751 {l : ℕ} (h : Derives (l+1) 751 0 1125899906842624 {13,43,61,127,151,383,751}) :
    Derives l 1117 0 2251799813685248 {61,127,151,383,751,1117} ∧
    Derives l 1531 0 4503599627370496 {13,43,61,127,151,751,1531} := by
  rcases h with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬2*(3^(0+1)*(∏ f∈({13,43,61,127,151,383,751} : Finset ℕ),f)) ≤ 1125899906842624) terminal)
  have cutoff := MathFleet.W406.Prime383Children.cutoff_751 row
  have p1117 := edges ⟨1,index 1 z (by omega)⟩ ⟨0,by decide⟩ {13,43} (by decide)
    (show 1 ≤ (1:ℕ) by decide) (show (751:ℕ) < 1117 by decide)
    (show 1117 < z by omega) (show Nat.Prime 1117 by decide +kernel)
    (show 1117 ∉ ({23,137,547}:Finset ℕ) by decide)
  have p1531 := edges ⟨2,index 2 z (by omega)⟩ ⟨0,by decide⟩ {383} (by decide)
    (show 1 ≤ (2:ℕ) by decide) (show (751:ℕ) < 1531 by decide)
    (show 1531 < z by omega) (show Nat.Prime 1531 by decide +kernel)
    (show 1531 ∉ ({23,137,547}:Finset ℕ) by decide)
  constructor
  · rw [show ({61,127,151,383,751,1117} : Finset ℕ) = insert 1117 (({13,43,61,127,151,383,751} : Finset ℕ) \ {13,43}) by decide]
    exact p1117
  · rw [show ({13,43,61,127,151,751,1531} : Finset ℕ) = insert 1531 (({13,43,61,127,151,383,751} : Finset ℕ) \ {383}) by decide]
    exact p1531

theorem necessary {l : ℕ} (h : Derives (l+2) 383 0 70368744177664 {13,43,47,61,127,151,383}) :
    Derives l 751 0 9007199254740992 {13,43,127,151,383,487,751} ∧
    Derives l 1531 0 2251799813685248 {13,43,47,127,151,487,1531} ∧
    Derives l 1117 0 2251799813685248 {61,127,151,383,751,1117} ∧
    Derives l 1531 0 4503599627370496 {13,43,61,127,151,751,1531} := by
  obtain ⟨h487,h751,_,_⟩ := MathFleet.W406.Optimal383.all_four_iff.mp h
  obtain ⟨a,b⟩ := under487 h487
  obtain ⟨c,d⟩ := under751 h751
  exact ⟨a,b,c,d⟩

end MathFleet.W406.Prime383ForcedGrandchildren
