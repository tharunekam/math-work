"""Test the four actual Kummer classes using the certified 42 separating characters."""
import argparse
import ast
import hashlib
import json
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
LANE=HERE.parents[1]
ALG=LANE/'c/chabauty43_higher/algebra43.json'
GLOBAL=LANE/'search2/rank-review/global-certification/review.json'
LOC=LANE/'general/rank43/locals18.txt'


def independent_masks(rows, cols):
    basis={}
    for r,bs in zip(rows,cols):
        while r and r.bit_length()-1 in basis:
            s,cs=basis[r.bit_length()-1]
            r^=s
            bs^=cs
        assert r
        basis[r.bit_length()-1]=(r,bs)
    assert sorted(basis)==list(range(42))
    sol=[0]*4
    for i in range(42):
        row,signs=basis[i]
        for k in range(4):
            bit=((signs>>k)&1)^((row&sol[k]).bit_count()&1)
            sol[k]|=bit<<i
    return sol


def main():
    par=argparse.ArgumentParser()
    par.add_argument('--gp',default='gp')
    gp=par.parse_args().gp
    coords=json.loads(ALG.read_text())
    assert len(coords)==13
    props=[]
    for den,vec in coords:
        assert den>0 and len(vec)==6
        props.append('Mod(('+'+'.join(f'({n})*x^{i}' for i,n in enumerate(vec))+f')/{den},pol6)')
    checks=[]
    rows=[]
    for line in LOC.read_text().splitlines():
        if line.startswith('valuation row '):
            checks.append([0,int(line.split()[2])])
        elif line.startswith('character row '):
            checks.append(ast.literal_eval(line.split(' mask ')[0].removeprefix('character row ')))
        else:
            continue
        rows.append(int(line.split(' mask ')[1]))
    init='pol6=x^6-6*x^4-6*x^3+54*x^2-12*x+14;\n'
    init+='allocpts=['+','.join(props)+'];\n'
    init+='ids='+str(checks)+';\n'
    code=init+(HERE/'points.gp').read_text()
    run=subprocess.run([gp,'-fq','-s','500000000'],input=code,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    tests=[int(s.split()[1]) for s in run.stdout.splitlines() if s.startswith('CHAR ')]
    assert len(tests)==42 and max(tests)<16
    vals=independent_masks(rows,tests)
    sel=json.loads(GLOBAL.read_text())['independent_kernel_masks']
    def span_masks(xs):
        t={0}
        for x in xs:
            t|={y^x for y in t}
        return t
    assert len(span_masks(vals))==16 and span_masks(vals)==span_masks(sel)
    print(json.dumps({'inputs':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (ALG,GLOBAL,LOC,Path(__file__),HERE/'points.gp')},
                      'kummer_masks_P_H_R_S':vals,'character_rows_on_four_points':tests,
                      'distinct_squareclasses_generated':len(span_masks(vals)),
                      'sha_2_dimension':0,'rank':4},indent=2))


if __name__=='__main__':
    main()
