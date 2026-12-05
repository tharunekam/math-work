"""Generate ordinary Lean decidable equalities for short ternary cancellation steps."""
from pathlib import Path
from spectrum_101 import coefficients
start = sorted([*range(1, 23), *range(79, 101)])
stages = [(start, [])]
for c in coefficients:
    steps, old = stages[-1]
    new = sorted(v for v in range(101)
                 for _ in range((old.count(v) + c*steps.count(v)) % 3))
    stages.append(([3*v % 101 for v in steps], new))
assert stages[-1][1] == [1, 100]
out = ['import MaskOperators','namespace Ramsey552.MaskCertificate',
       'open MaskOperators','set_option maxRecDepth 20000',
       'private theorem advance {c : Nat} {cs : List Nat} {s t u v : List Int}',
       '    (hp : scale s=t) (hq : addMask c s u=v) (tail : mix cs t v=[1,100]) :',
       '    mix (c::cs) s u=[1,100] := by simpa only [mix,hp,hq] using tail']
for i,(steps, old) in enumerate(stages):
    out += [f'private def s{i} : List Int := {steps}', f'private def v{i} : List Int := {old}']
for i in reversed(range(50)):
    out += [f'private theorem tail{i} : mix (Mask101.coeffs.drop {i}) s{i} v{i}=[1,100] :=',
            f'  advance (t:=s{i+1}) (v:=v{i+1}) (by decide) (by decide) ' +
            (f'tail{i+1}' if i<49 else '(by rfl)')]
out += ['theorem certificate : mix Mask101.coeffs initial []=[1,100] := tail0',
        '#print axioms certificate', 'end Ramsey552.MaskCertificate']
Path('MaskCertificate.lean').write_text('\n'.join(out)+'\n')
