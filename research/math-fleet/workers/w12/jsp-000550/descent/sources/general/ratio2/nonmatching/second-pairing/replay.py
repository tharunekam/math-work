"""Reconstruct the direct or either translated route to the nonzero Cassels–Tate pairing."""
import argparse
import ast
import json
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('--gp', required=True)
parser.add_argument('--mask', type=int, required=True, choices=[2277420, 11248096, 12894384])
args = parser.parse_args()
here = Path(__file__).resolve().parent
nonmatch, base = here.parent, here.parent.parent
verified = base / 'matching-pairing' / 'verified'
old = base / 'matching-pairing' / 'fisher-local'
modeldata = json.loads((base / 'matching-points' / 'alternate-covers' / 'models.json').read_text())
direct = args.mask == 2277420
original = {2277420: 2277420, 11248096: 2277420, 12894384: 10649644}[args.mask]
control = original ^ args.mask
if direct:
    data = json.loads((here / 'direct_2277420.json').read_text())
    data['sum_matching_mask'] = data['matching_mask']
    data['sum_matching_square_divisor'] = data['matching_square_divisor']
    data['original_sum_ternary_point'] = data['ternary_point']
else:
    assert control in json.loads((base / 'matching-pairing' / 'cosets.json').read_text())['known']
    model, = [m for m in modeldata if m['mask'] == original]
    data = json.loads((here / f'route_{args.mask}.json').read_text())
    assert data['translated_mask'] == args.mask
compact = json.loads((nonmatch / 'compact.json').read_text())
n = json.loads((nonmatch / 'point1.json').read_text())
assert data['sum_matching_mask'] == 13860996 ^ args.mask
files = [base / n for n in ('classes.gp', 'pair.gp', 'shared45.gp', 'outer_fields.gp', 'matching-descent/global.gp')]
files += [verified / n for n in ('setup.gp', 'fisher.gp', 'fisher_product.gp')]
files += [old / n for n in ('charts_verify.gp', 'charts.gp', 'evaluate.gp')]
files += [nonmatch / 'first-pairing' / 'global.gp', here / 'global.gp', here / 'local.gp']
sden, snum = n['matching_square_divisor']
tden, tnum = data['sum_matching_square_divisor']
lines = ['bf=pairnf;Mnf=nfinit(p45);projT=varhigher("projT",x);']
if direct:
    lines += [
        f'read("{verified}/point2277420.gp");',
        'U=matrix(2,2,i,j,nfbasistoalg(bf,Col(chartBasis[3][2*(i-1)+j])));',
        'F1=changeFisher(fisherData(currentMask,pointMatrix),U);',
    ]
else:
    wden, wnum = data['first_quartic_square_multiplier_in_marked_field']
    lines += [
        f'F1=mkCubic({model["integral_quartic"]});c1=rawData({args.mask})[3];',
        f'F1[4]=rel7(nfbasistoalg(Mnf,Col({wnum})/{wden}));',
        'if(c1*F1[4]^2!=F1[2],error("wrong identification of alternate covering"));',
        'fromK(v)=nfbasistoalg(pairnf,Col(v[2]))/v[1];',
        f'udat={data["first_quartic_good_chart_row_major"]};U=matrix(2,2,i,j,fromK(udat[2*(i-1)+j]));',
        'F1=changeFisher(F1,U);',
    ]
lines += [
    f'ex=rel7(nfbasistoalg(Mnf,Col({compact["image_M45"]})));',
    'if(!nfeltissquare(pairnf,norm(ex)),error("bad projected component"));',
    'rawData(m)=newData(m);',
    f's1=nfbasistoalg(Jn,Col({snum})/{sden});sj=s1;',
    f'F2=changeFisher(fisherData(13860996,{n["ternary_point"]}),matid(2));',
    f's3=nfbasistoalg(Jn,Col({tnum})/{tden});sj=s3;',
    f'currentMask={data["sum_matching_mask"]};pointMatrix={data["original_sum_ternary_point"]};',
    f'read("{verified}/verify.gp");',
    'F3=changeFisher(fisherData(currentMask,pointMatrix),matid(2));',
    f'qd=mixedProduct({args.mask},F1,F2,F3,s1,s3);',
    'default(realprecision,250);bf=bnfinit(pairpoly,1);',
    f'translatedLocal(qd,{data["finite_points"]},{data["real_parameters"]});',
]
with tempfile.TemporaryDirectory() as tmp:
    f = Path(tmp) / 'run.gp'
    f.write_text('\n'.join(lines)+'\n')
    proc = subprocess.run([args.gp, '-q', '-s', '950M', *files, f],
                          capture_output=True, text=True, check=True)
if proc.stderr:
    raise RuntimeError(proc.stderr)
def parse(tag):
    row, = [l for l in proc.stdout.splitlines() if l.startswith(tag + ' ')]
    return ast.literal_eval(row[len(tag)+1:])
ss, size, r, good = parse('IDEAL')
finite, fs, real, rs, total = parse('SIGNS')
assert total == -1 and any(l.startswith('COVER ') for l in proc.stdout.splitlines())
print(json.dumps(dict(original_matching_class=original, first_cover_mask=args.mask,
    actual_global_control=control, projected_class=[13860996,512171], sum_elliptic_map_checked=True,
    complementary_ideal_smith_invariants=ss, rank_one_cyclic_norm=size, rank_one_cyclic_residue=r,
    good_symbol=good, finite_symbols_with_point_witness_flag=finite, finite_product=fs,
    real_symbols=real, real_product=rs, pairing_sign=total), indent=2))
