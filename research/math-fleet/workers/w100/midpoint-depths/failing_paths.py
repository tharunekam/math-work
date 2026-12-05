"""Find a dyadic path on which Jones's interval lower test still fails."""
import argparse
import ast
import json
import hashlib
import math
from pathlib import Path
import re

SOURCE_FILE = 'EuclideanMidpointRigidity/SpectralIntervals.lean'
WITNESS = re.compile(r'⟨([^,\n]+), (false|true), (false|true),\s*(\[[^\]]+\]),\s*(\[[^\]]+\]), (\d+)⟩')
CASE = re.compile(r'(def case(\d+) : MixedCertificate :=.*?)\n\nprivate def row\2 : Row :=', re.S)


def first_failure(p, subdivisions):
    # Coefficients are scaled by one positive integer at each subdivision.
    # Scaling preserves the sign of the recursive lower estimate.
    lo = 0
    for a in reversed(p):
        lo = a + min(0, lo)
    if lo >= 0:
        return None
    if subdivisions == 0:
        return []
    degree = len(p)-1
    left = [a << (degree-i) for i,a in enumerate(p)]
    result = first_failure(left, subdivisions-1)
    if result is not None:
        return [False,*result]
    right = [sum(math.comb(j,i)*left[j] for j in range(i,degree+1)) for i in range(degree+1)]
    result = first_failure(right, subdivisions-1)
    if result is not None:
        return [True,*result]
    return None


def generate(jones, output):
    output.mkdir(parents=True,exist_ok=True)
    source = (jones/SOURCE_FILE).read_bytes()
    if hashlib.sha256(source).hexdigest() != 'ab89107df26728288b91757e83b92e0d4af9f203b99419392a093e65d2d6e483':
        raise ValueError('Choose the pinned Jones spectral source')
    raw = source.decode()
    all_paths = []
    for case,n in CASE.findall(raw):
        namespace = 'SpectralAudit.Case'+n
        lines = [f'import W100Data{n}', 'import DepthPath', f'namespace {namespace}',
                 'open SpectralAudit.IntervalPolynomial SpectralAudit.Depth',
                 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000']
        header = list(lines)
        matches=list(WITNESS.finditer(case))
        if len(matches) != 3:
            raise ValueError('Unexpected Jones certificate')
        for field,match in zip(['aSign','cSign','detSign'],matches):
            d = int(match[6])
            moves = first_failure(ast.literal_eval(match[5]),d-1)
            if moves is None or len(moves) != d-1:
                raise ValueError(f'Missing lower-bound obstruction for case {n}, {field}')
            path = '['+', '.join('true' if b else 'false' for b in moves)+']'
            poly=f'published.{field}.core'
            proof = [f'private theorem {field}_path : failingPath {path} {poly} = true := by decide +kernel',
                      f'theorem {field}_minimal : ∀ k < published.{field}.depth, check k {poly} = false := by',
                      '  intro k hk',
                      f'  exact all_smaller_fail _ (failingPath_sound _ _ {field}_path) k (Nat.le_of_lt_succ hk)',
                      f'#print axioms {field}_minimal']
            lines.extend(proof)
            (output/f'PathCase{n}_{field}.lean').write_text('\n'.join(header+proof+['end '+namespace])+'\n')
            positive={'aSign':3,'cSign':6,'detSign':9}[field]
            exact = [f'import W100Proof{n}_verified_{positive}', f'import PathCase{n}_{field}', 'import ExactDepth',
                     f'namespace {namespace}', 'open SpectralAudit.IntervalPolynomial SpectralAudit.Depth',
                     f'theorem {field}_valid_iff (k : Nat) :',
                     f'    check k {poly} = true ↔ published.{field}.depth ≤ k :=',
                     f'  first_valid_depth verified_{positive} {field}_minimal k',
                     f'#print axioms {field}_valid_iff','end '+namespace]
            (output/f'ExactCase{n}_{field}.lean').write_text('\n'.join(exact)+'\n')
            all_paths.append({'interval':int(n),'witness':field,'first_valid_depth':d,'left_right_path':''.join('R' if b else 'L' for b in moves)})
        lines.append('end '+namespace)
        (output/f'PathCase{n}.lean').write_text('\n'.join(lines)+'\n')
    if len(all_paths)!=27: raise ValueError('Expected all 27 sign polynomials')
    (output/'paths.json').write_text(json.dumps(all_paths,indent=2)+'\n')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('jones',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    generate(a.jones,a.output)
