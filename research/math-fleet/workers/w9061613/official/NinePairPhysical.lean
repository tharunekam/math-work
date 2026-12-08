import FixedCornerProfile
import NinePairAll

namespace PentominoDoublePhysical
open OMA.S_oeis_a214294 PentominoPhysical PentominoDirectDouble

theorem nine_pair_admitted {n a b : Nat} (large : 15≤n) (av : a<81) (bv : b<81)
    (order : a<b) {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (local : ∀ x<9, ∀ y<9, defect (n:=n) F (x,y) ↔
      ((x,y)=(a/9,a%9) ∨ (x,y)=(b/9,b%9))) : PentominoNinePairTable.accepted a b=true := by
  cases v : PentominoNinePairTable.accepted a b with
  | true => rfl
  | false =>
    exfalso
    apply fixed_profile_refutation (d:=9) (used:=marked a b) large (by decide) pack
      (nodes:=PentominoNinePairTable.node) (fuel:=21) (start:=PentominoNinePairTable.root a b)
    · intro p wanted
      have core : p/17<9 ∧ p%17<9 := by simpa [demand] using wanted
      rw [marked_bit,local _ core.1 _ core.2]
      simp only [Prod.mk.injEq]
      unfold point
      omega
    · intro p markedP
      rcases (marked_bit a b p).mp markedP with eq|eq <;> subst p <;>
        simp [demand,point] <;> omega
    · exact PentominoNinePairTable.rejected av bv order v

end PentominoDoublePhysical
#print axioms PentominoDoublePhysical.nine_pair_admitted
