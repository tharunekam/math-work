import MaskSeed
import TailCatalogue

/-!
Rooted incidence classifications transport across interchange of the two
colors. Reuse the existing dual tree isomorphism, which fixes all four
tail labels and therefore transposes their incidence mask exactly.
Session sess-20261210-0059-a615.
-/
namespace Cage70.Checker
open Erdos64Cage35 Erdos64Cage35.TailCatalogue
open private dualPEquiv dualPEquiv_fix dualPEquiv_symm_fix ValidInc.dual_tree from Normal35

def ClassifiesMask (b c : Models) (m : ℕ) : Prop :=
  ∀ R : Lab → Lab → Bool, ValidInc 35 R → HasTree 35 R →
    tailBlock R = maskBit m → Supports b c R

theorem classifiesMask_of_checked {b c : Models} (m : ℕ) (cert : Cert)
    (ok : checkFrom b c cert (seed m true) (seed m false) = true) :
    ClassifiesMask b c m := by
  intro R h ht hm
  exact classify_mask m h ht hm cert ok

theorem classifiesMask_of_dual {b c : Models} {m n : ℕ}
    (trans : ∀ i j : Fin 4, maskBit n j i = maskBit m i j)
    (checked : ClassifiesMask b c m) : ClassifiesMask b c n := by
  intro R h ht hm
  let d := dualPEquiv 35 (by decide)
  let S := fun x z => R (d.symm z) (d x)
  have hs : ValidInc 35 S ∧ HasTree 35 S := ValidInc.dual_tree (by decide) h ht
  have dualMask : tailBlock S = maskBit m := by
    funext i j
    have fi : d (excessIndex i) = excessIndex i :=
      dualPEquiv_fix (by decide) _ (Or.inr (by change 31 ≤ 31 + i.val; omega))
    have fj : d.symm (excessIndex j) = excessIndex j :=
      dualPEquiv_symm_fix (by decide) _ (Or.inr (by change 31 ≤ 31 + j.val; omega))
    change R (d.symm (excessIndex j)) (d (excessIndex i)) = _
    rw [fi, fj]
    exact (congrFun (congrFun hm j) i).trans (trans i j)
  exact supports_of_transpose
    (supports_of_relabel (R := fun x z => R z x) d d.symm (checked S hs.1 hs.2 dualMask))

/-- Six dual pairs and ten self-dual classes suffice for the 22-entry catalogue. -/
theorem catalogue_of_sixteen {b c : Models}
    (h4382 : ClassifiesMask b c 4382)
    (h4396 : ClassifiesMask b c 4396)
    (h4397 : ClassifiesMask b c 4397)
    (h4412 : ClassifiesMask b c 4412)
    (h4414 : ClassifiesMask b c 4414)
    (h4458 : ClassifiesMask b c 4458)
    (h4459 : ClassifiesMask b c 4459)
    (h4680 : ClassifiesMask b c 4680)
    (h4681 : ClassifiesMask b c 4681)
    (h4697 : ClassifiesMask b c 4697)
    (h4698 : ClassifiesMask b c 4698)
    (h4699 : ClassifiesMask b c 4699)
    (h4700 : ClassifiesMask b c 4700)
    (h4702 : ClassifiesMask b c 4702)
    (h4970 : ClassifiesMask b c 4970)
    (h4972 : ClassifiesMask b c 4972) :
    ∀ k : Fin 22, ClassifiesMask b c (rep k) := by
  intro k
  fin_cases k
  · exact h4382
  · exact h4396
  · exact h4397
  · exact classifiesMask_of_dual (m := 4412) (n := 4398) (by decide) h4412
  · exact h4412
  · exact h4414
  · exact h4458
  · exact h4459
  · exact classifiesMask_of_dual (m := 4458) (n := 4668) (by decide) h4458
  · exact classifiesMask_of_dual (m := 4459) (n := 4669) (by decide) h4459
  · exact h4680
  · exact h4681
  · exact classifiesMask_of_dual (m := 4697) (n := 4683) (by decide) h4697
  · exact h4697
  · exact h4698
  · exact h4699
  · exact h4700
  · exact h4702
  · exact classifiesMask_of_dual (m := 4970) (n := 4732) (by decide) h4970
  · exact classifiesMask_of_dual (m := 4702) (n := 4954) (by decide) h4702
  · exact h4970
  · exact h4972

end Cage70.Checker
#print axioms Cage70.Checker.classifiesMask_of_checked
#print axioms Cage70.Checker.classifiesMask_of_dual
#print axioms Cage70.Checker.catalogue_of_sixteen
