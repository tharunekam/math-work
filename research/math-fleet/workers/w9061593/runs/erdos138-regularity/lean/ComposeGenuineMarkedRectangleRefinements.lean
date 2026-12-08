import SelectGenuineMarkedRectangleStep

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- Compose two choices of positive marked rectangles, retaining the
exact physical origin, product stride, and the same original-site
density on the final set. -/
def OriginalMarkedRectangleRefinement.compose {W H r s K J : ℕ}
    {S : Finset (Fin W × Fin H)} {δ : ℝ} (P : OriginalMarkedRectangleRefinement r K S δ)
    (Q : OriginalMarkedRectangleRefinement s J P.marks δ) :
    OriginalMarkedRectangleRefinement (r*s) J S δ where
  w := Q.w
  h := Q.h
  wlo := Q.wlo
  whi := Q.whi
  hlo := Q.hlo
  hhi := Q.hhi
  x₀ := P.x₀+Q.x₀*r
  y₀ := P.y₀+Q.y₀*r
  xstart := by simpa only [P.xval] using (P.x ⟨Q.x₀,Q.xstart⟩).isLt
  ystart := by simpa only [P.yval] using (P.y ⟨Q.y₀,Q.ystart⟩).isLt
  x := fun j => P.x (Q.x j)
  y := fun j => P.y (Q.y j)
  xval j := by rw [P.xval,Q.xval]; ring
  yval j := by rw [P.yval,Q.yval]; ring
  marks := Q.marks
  origin z := (Q.origin z).trans (P.origin (Q.x z.1,Q.y z.2))
  mass := Q.mass

end E138Regularity.PhysicalProbeSampling
