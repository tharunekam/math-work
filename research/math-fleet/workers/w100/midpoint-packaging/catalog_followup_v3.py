"""Port ordinary Jones source to catalog Mathlib 0df444a and Lean 4.33.1."""
import argparse
from pathlib import Path
import re

CONVERSION = {
    "MidpointFourthJet", "SpatialTaylor", "ApproximationRemainder", "AxialForceRates",
    "AxialChords", "AxialResponse", "ResponseLinearity", "DirichletBoundary",
}
SMOOTH = {
    "CriticalSection", "MovingJets", "SecondProlongation", "SectionJetTransport", "GradientSixth",
    "GeometricSixth", "MidpointJetEquations", "AxisTransport", "StraightMaxima", "RulingTransport",
    "GeodesicForceJets",
}
BOUNDS = {
    "JetAlgebra": ["coefficient", "continuous"],
    "SpatialProlongation": ["prolongation_of_quartic", "first_prolongation"],
    "ForceRemainder": ["residual", "remainder", "force_error"],
    "SixthComparison": ["sixth_geodesic_comparison"],
    "SecondProlongation": ["second_prolongation"],
    "AxisTransport": ["axis", "transport"],
}
def port(name, source):
    text = source.replace('ite_eq_left','if_pos').replace('ite_eq_right','if_neg')
    text = text.replace('MvPolynomial.monomial_mul_monomial', 'MvPolynomial.monomial_mul')
    if 'Nat.strong_induction_on with' in text:
        text = re.sub(r'(induction [^\n]*using Nat\.strong_induction_on with\s*\| )ind\b', r'\1h', text)
    # The catalog statement imports all of Mathlib.  An adjacent operator can
    # otherwise be tokenized as subgraph order, matroid order, or the ℝ* type.
    text = re.sub(r'(⟫_ℝ)(?=[*+\-=<>≤≥])', r'\1 ', text)
    text = re.sub(r'([<≤≥>])(?=[A-Za-z])', r'\1 ', text)
    if name in CONVERSION:
        text = re.sub(r'\bconvert(?=\s)', 'convert!', text)
    if name == 'Basic':
        anchor = '    (cubicSubspace d)\n\nend\n'
        if text.count(anchor) != 1:
            raise ValueError('Unexpected normed-space declaration')
        text = text.replace(anchor,'''    (cubicSubspace d)

instance cubicMulAction (d : ℕ) : MulAction ℝ (Cubic d) :=
  (cubicNormedSpace d).toModule.toDistribMulAction.toMulAction

end
''')
    if name in SMOOTH:
        # The newer Mathlib simp extension for finite differentiability below ∞
        # is absent from the catalog's WithTop ENat representation.
        witness = ('by first | assumption | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 1 '
                   '| exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 2 '
                   '| exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 3 '
                   '| exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 4 '
                   '| exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 6 | simp')
        text = re.sub(r'\.(fderiv_right|of_le) \(by simp\)',lambda m:'.'+m[1]+' ('+witness+')',text)
        smooth_second = ('by simpa only [minSmoothness_of_isRCLikeNormedField] using '
                         '(ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 2)')
        text = text.replace('isSymmSndFDerivAt (by simp)', 'isSymmSndFDerivAt ('+smooth_second+')')
    if name == 'JetAlgebra':
        end = '    fourthDirichlet secondJetVelocity thirdJetVelocity fourthJetVelocity\n  fun_prop'
        if text.count(end) != 1:
            raise ValueError('Unexpected residual continuity proof')
        text = text.replace(end, end.replace('\n  fun_prop', ' K\n  fun_prop'))
    if name not in SMOOTH:
        finite = ('by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ '
                  '| exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp')
        text = text.replace('.of_le (by simp)', '.of_le (' + finite + ')')
        midpoint = ('by simpa only [minSmoothness_of_isRCLikeNormedField] using '
                    '(ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 2)')
        text = text.replace('isSymmSndFDerivAt (by simp)', 'isSymmSndFDerivAt (' + midpoint + ')')
    if name in BOUNDS:
        names = BOUNDS[name]
        # Limit ordinary elaborator resources at individual declarations.
        decl = re.compile(r'(?m)^((?:private )?(?:noncomputable )?(?:theorem|lemma) ([A-Za-z0-9_\']+))')
        def bound(m):
            if not any(part in m[2] for part in names):
                return m[0]
            return ('set_option maxHeartbeats 2000000 in\nset_option maxRecDepth 16000 in\n'
                    'set_option synthInstance.maxHeartbeats 180000 in\n'+m[0])
        text = decl.sub(bound,text)
    if name == 'DirichletTables':
        for n in (5,6):
            start = text.index(f'private theorem boundary{n} (')
            a = text.index('  unfold boundaryTest\n',start)
            b = text.index('  rw [force',a)
            text = (text[:a]+f'  have hindex : ((paths negative)[{n}]?).getD [] = path{n} negative := rfl\n'
                    +'  simp only [boundaryTest, hindex]\n'+text[b:])
    return text

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('modules',type=Path)
    args=ap.parse_args()
    for path in sorted(args.modules.glob('*.lean')):
        original=path.read_text()
        changed=port(path.stem,original)
        if original != changed:
            tmp=path.with_suffix('.catalog-tmp')
            tmp.write_text(changed)
            tmp.replace(path)
            print(path.name)

if __name__=='__main__':
    main()
