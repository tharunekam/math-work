"""Generate the explicit 36-row kernel checks from the published coefficient table.

All theorem bodies use kernel definitional reduction of the supplied finite polynomials.
The same source generator serves the local and hosted verified build.
"""
from pathlib import Path
import sys
root = Path(sys.argv[1])
opening = """namespace W102.Sextic323.Interpolant
open W102.TernarySignedDegree W102.BareCubic323 W102.Sextic323.QuinticPolynomials
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
"""
closing = "\nend W102.Sextic323.Interpolant\n"
stages = []
for lo in range(0,36,3):
    name=f"SexticFitRows323_{lo:02d}"
    stages.append(name)
    proof=""
    for r in range(lo,lo+3):
        proof += f"\ntheorem fits{r} : RowFits coefficients .r{r} := by\n"
        proof += "  constructor <;> funext i <;> cases i <;> rfl\n"
    (root/(name+".lean")).write_text("import SexticCoefficientData323\n\n"+opening+proof+closing)
out="\n".join("import "+name for name in stages)+"\n\n"+opening
out+="\ntheorem every_row_fits (r : Row) : RowFits coefficients r := by\n  cases r\n"
out+="".join("  · exact fits"+str(i)+"\n" for i in range(36))
out+="""
theorem signed_sextic_interpolant (L : Point → T) (lin : Additive L) :
    ∃ terms : List (Monomial H),
      (∀ m ∈ terms, m.verticalExponent + m.horizontalIndices.length ≤ 6) ∧
      SignedObservations L (evalPolynomial terms) := by
  exact ⟨coefficients.map (asScalar L), scalar_degree L coefficients,
    scalar_observations L lin coefficients every_row_fits⟩

theorem least_degree_six_for_nonzero_component
    (L : Point → T) (lin : Additive L) (nonzero : ∃ v, L v ≠ 0) :
    (∃ terms : List (Monomial H),
      (∀ m ∈ terms, m.verticalExponent + m.horizontalIndices.length ≤ 6) ∧
      SignedObservations L (evalPolynomial terms)) ∧
    ¬ ∃ terms : List (Monomial H), Quintic terms ∧ SignedObservations L (evalPolynomial terms) := by
  refine ⟨signed_sextic_interpolant L lin, ?_⟩
  intro impossible
  obtain ⟨p, degree, observed⟩ := impossible
  obtain ⟨v, hv⟩ := nonzero
  exact hv (no_nonzero_degree_five_component L lin p degree observed v)
"""
(root/"SexticInterpolation323.lean").write_text(out+closing)
