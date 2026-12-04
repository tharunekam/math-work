"""Verify the first pairing involving the projected-unit Selmer direction."""
import argparse
import ast
import json
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('--gp', required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
nonmatch = here.parent
base = nonmatch.parent
verified = base / 'matching-pairing' / 'verified'
old = base / 'matching-pairing' / 'fisher-local'
compact = json.loads((nonmatch / 'compact.json').read_text())
files = [base / n for n in ('classes.gp', 'pair.gp', 'shared45.gp', 'outer_fields.gp', 'matching-descent/global.gp')]
files += [verified / n for n in ('setup.gp', 'fisher.gp', 'fisher_product.gp')]
files += [old / n for n in ('charts_verify.gp', 'charts.gp', 'evaluate.gp', 'places.gp')]
files += [here / 'global.gp', here / 'local.gp']
lines = [f'read("{verified}/point8404992.gp");',
         'bf=pairnf;U=matrix(2,2,i,j,nfbasistoalg(pairnf,Col(chartBasis[1][2*(i-1)+j])));',
         'F1=changeFisher(fisherData(currentMask,pointMatrix),U);',
         f'ex=rel7(nfbasistoalg(nfinit(p45),Col({compact["image_M45"]})));',
         'if(!nfeltissquare(pairnf,norm(ex)),error("wrong transfer norm"));',
         'rawData(m)=newData(m);']
for i, mask in enumerate((13860996, 13860996 ^ 8404992), 1):
    p = json.loads((nonmatch / f'point{i}.json').read_text())
    assert p['matching_mask'] == mask
    den, vec = p['matching_square_divisor']
    lines += [f's{i}=nfbasistoalg(Jn,Col({vec})/{den});sj=s{i};',
              f'F{i+1}=changeFisher(fisherData({mask},{p["ternary_point"]}),matid(2));']
lines += ['o=newPair(F1,F2,F3,s1,s2);', 'default(realprecision,250);bf=bnfinit(pairpoly,1);', 'localProduct(o);']
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / 'driver.gp'
    driver.write_text('\n'.join(lines)+'\n')
    run = subprocess.run([args.gp, '-q', '-s', '930M', *files, driver],
                         capture_output=True, text=True, check=True)
if run.stderr:
    raise RuntimeError(run.stderr)
def parse(tag):
    row, = [l for l in run.stdout.splitlines() if l.startswith(tag + ' ')]
    return ast.literal_eval(row[len(tag)+1:])
ss, n, r, good = parse('IDEAL')
finite, fs, real, rs, total = parse('SIGNS')
print(json.dumps(dict(matching_class=8404992, nonmatching_component=[13860996, 512171],
    complementary_ideal_smith_invariants=ss, rank_one_cyclic_norm=n, rank_one_cyclic_residue=r,
    good_symbol=good, finite_symbols=finite, finite_product=fs, real_symbols=real,
    real_product=rs, pairing_sign=total), indent=2))
