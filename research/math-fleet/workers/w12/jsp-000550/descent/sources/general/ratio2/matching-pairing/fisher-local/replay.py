"""Replay the complete Fisher pairing from the frozen original conic points."""
import argparse
import ast
import json
from pathlib import Path
import subprocess
import tempfile

ap = argparse.ArgumentParser()
ap.add_argument('--gp', required=True)
args = ap.parse_args()
here = Path(__file__).resolve().parent
verified = here.parent / 'verified'
base = here.parent.parent
masks = [8404992, 10649644, 2277420]
sources = [base / name for name in
           ['classes.gp', 'pair.gp', 'shared45.gp', 'outer_fields.gp', 'matching-descent/global.gp']]
sources += [verified / name for name in ['setup.gp', 'fisher.gp', 'fisher_product.gp']]
sources += [here / name for name in ['charts.gp', 'places.gp', 'charts_verify.gp', 'dyadic_norms.gp', 'evaluate.gp']]
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / 'compute.gp'
    rows = ['bf=pairnf;F=vector(3);']
    for i, mask in enumerate(masks, 1):
        rows.append(f'read("{verified}/point{mask}.gp");')
        rows.append(f'TT=matrix(2,2,j,k,nfbasistoalg(bf,Col(chartBasis[{i}][2*(j-1)+k])));')
        rows.append(f'F[{i}]=changeFisher(fisherData(currentMask,pointMatrix),TT);')
    rows.append(f'evalFisher(F,{masks});')
    driver.write_text('\n'.join(rows)+'\n')
    run = subprocess.run([args.gp, '-q', '-s', '800M', *sources, driver],
                         check=True, capture_output=True, text=True)
if run.stderr:
    raise RuntimeError(run.stderr)
stored = json.loads((here / 'cyclic_good.json').read_text())
evidence, = [l for l in run.stdout.splitlines() if l.startswith('CYCLIC EVIDENCE ')]
observed = ast.literal_eval(evidence.removeprefix('CYCLIC EVIDENCE '))
assert observed == [stored[key] for key in (
    'norm', 'residue', 'jacobi', 'numerator_basis_vector', 'ideal_basis_columns_as_matrix_rows'
)]
line, = [l for l in run.stdout.splitlines() if l.startswith('FISHER LOCAL ')]
n, b, good, bad, finite, reals, sign_real, total = ast.literal_eval(line.removeprefix('FISHER LOCAL '))
print(json.dumps(dict(masks=masks, good_ideal_norm=n, cyclic_residue=b, good_product=good,
                      finite=bad, finite_product=finite, real=reals, real_product=sign_real,
                      pairing_sign=total), indent=2))
