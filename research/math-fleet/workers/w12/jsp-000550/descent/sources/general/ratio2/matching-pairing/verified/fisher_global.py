"""Reconstruct all three Fisher invariants and their exact product square root."""
from pathlib import Path
import argparse
import ast
import json
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--gp", required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
base = here.parent.parent
masks = [8404992, 10649644, 2277420]
sources = [base / name for name in
           ['classes.gp', 'pair.gp', 'shared45.gp', 'outer_fields.gp', 'matching-descent/global.gp']]
sources += [here / name for name in ['setup.gp', 'fisher.gp', 'fisher_product.gp']]
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / 'build.gp'
    commands = ['F=vector(3);']
    for i, m in enumerate(masks, 1):
        commands.append(f'read("{here}/point{m}.gp");F[{i}]=fisherData(currentMask,pointMatrix);')
    commands += [
        'ecq(v)={my(cc=Vecrev(lift(v)),dd=denominator(cc));return([dd,dd*cc]);}',
        f'ans=proveProduct(F,{masks});t=F[1][8];',
        'print("CERTIFIED FISHER DATA ",[vector(3,i,ecq(polcoef(lift(ans[1]),i-1))),'
        'vector(3,i,ecq(polcoef(ans[2],i-1,t))),ecq(ans[3])]);',
    ]
    driver.write_text('\n'.join(commands) + '\n')
    run = subprocess.run([args.gp, '-q', '-s', '750M', *sources, driver],
                         check=True, capture_output=True, text=True)
if run.stderr:
    raise RuntimeError(run.stderr)
line, = [v for v in run.stdout.splitlines() if v.startswith("CERTIFIED FISHER DATA ")]
root, quadratic, leading = ast.literal_eval(line.removeprefix("CERTIFIED FISHER DATA "))
print(json.dumps(dict(masks=masks, product_square_root=root, fisher_quadratic=quadratic,
                      second_quartic_leading_coefficient=leading), indent=2))
