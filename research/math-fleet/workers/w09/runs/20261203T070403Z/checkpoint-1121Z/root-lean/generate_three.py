"""Emit exact, independently reproducible kernel certificates for n=5..39.

The mathematical verifier three_level.py remains independent of Lean's
reflection path. Every positive-coefficient check is split by the exponent
of the largest gap, limiting each kernel computation to one coefficient row.
"""
from pathlib import Path
import importlib.util
import json
import hashlib

here = Path(__file__).resolve().parent
source = here.parent / 'root/finite_top/three_level.py'
spec = importlib.util.spec_from_file_location('three_level', source)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
records = {}
for n in range(5, 40):
    receipt, monomials = module.certificate(n)
    r = 2*n-2
    weights = [monomials.get((i, j, r-i-j), 0) for i in range(5) for j in range(5)]
    records[n] = (receipt['normalization'], weights)

data = ['import ThreeNumbers', '', 'namespace MO121687.ThreeData', '',
        'def denominator : ℕ → ℕ']
data += [f'  | {n} => {D}' for n, (D, _) in records.items()]
data += ['  | _ => 0', '', 'def weights : ℕ → Array ℕ']
data += [f'  | {n} => #[{", ".join(map(str, w))}]' for n, (_, w) in records.items()]
data += ['  | _ => #[]', '', 'end MO121687.ThreeData', '']
(here / 'ThreeData.lean').write_text('\n'.join(data))

for n, (D, weights) in records.items():
    r = 2*n-2
    lines = ['import ThreeData', 'import Mathlib.Tactic.IntervalCases', '',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
             'namespace MO121687.ThreeData', 'open ThreeCertificate', '']
    for k in range(r+1):
        lines += [f'private theorem row_{n}_{k} :',
                  f'    checkRow {n} (denominator {n}) (weights {n}) {k} = true := by',
                  '  decide +kernel', '']
    lines += [f'theorem check_{n} : check {n} (denominator {n}) (weights {n}) = true := by',
              '  apply check_of_rows', '  intro k hk',
              f'  have hk\' : k ≤ {r} := by simpa [degree] using hk',
              '  interval_cases k']
    lines += [f'  · exact row_{n}_{k}' for k in range(r+1)]
    lines += ['', f'#print axioms check_{n}', 'end MO121687.ThreeData', '']
    (here / f'ThreeRows{n}.lean').write_text('\n'.join(lines))

    rep = ['import ThreeData', 'import EndpointRepresentation',
           'import Mathlib.Tactic.IntervalCases', '',
           'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
           'namespace MO121687.ThreeData', 'open Finset', '']
    rep += [f'private theorem denominators_{n} :',
            f'    ∀ s ∈ range {n}, CertifiedChoose.choose {n} (Full.singletons {n} s) *',
            f'      (denominator {n} / CertifiedChoose.choose {n} (Full.singletons {n} s)) = denominator {n} := by',
            '  decide +kernel', '']
    for i in range(5):
        for j in range(5):
            rep += [f'private theorem weight_{n}_{i}_{j} :',
                    f'    Full.weight (weights {n}) {i} {j} = Full.computedWeight {n} (denominator {n}) {i} {j} := by',
                    '  decide +kernel', '']
    rep += [f'theorem representation_{n} : Full.checkRepresentation {n} (denominator {n}) (weights {n}) = true := by',
            '  apply decide_eq_true_iff.mpr',
            f'  refine ⟨by decide +kernel, denominators_{n}, ?_⟩',
            '  intro i hi j hj',
            '  have hi\' : i ≤ 4 := by have := mem_range.mp hi; omega',
            '  have hj\' : j ≤ 4 := by have := mem_range.mp hj; omega',
            '  interval_cases i <;> interval_cases j']
    rep += [f'  · exact weight_{n}_{i}_{j}' for i in range(5) for j in range(5)]
    rep += ['', f'#print axioms representation_{n}', 'end MO121687.ThreeData', '']
    (here / f'ThreeRepresentation{n}.lean').write_text('\n'.join(rep))

manifest = {'dimensions': [5, 39], 'rows': sum(2*n-1 for n in records),
            'coefficients': sum((2*n-1)*(2*n)//2 for n in records),
            'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'independent_math_verifier_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'status': 'generated; only matching successful Lean receipts count as checked'}
(here / 'three-generated.json').write_text(json.dumps(manifest, indent=2)+'\n')
print(json.dumps(manifest))
