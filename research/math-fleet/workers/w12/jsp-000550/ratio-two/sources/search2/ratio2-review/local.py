"""Independent two-prime sieve, testing each class against each local rational squareclass."""
import argparse
import ast
import collections
import hashlib
import json
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
FIELD=HERE/'field.json'
PRODUCER=ROOT/'general/ratio2/local.txt'


def vdef(x,p):
    residues=[x+a for a in (-2,-1,0,1,2)]
    # The product/LCM excess valuation is sum_j max(0,count(p^j)-1).
    # For five consecutive terms, p^j>4 can contribute at most once.
    q=p
    value=0
    while q<=4:
        value+=max(0,sum(r%q==0 for r in residues)-1)
        q*=p
    return value


def candidate_dirs(p,h):
    m=p**h
    out=[]
    for inv in (0,1):
        for t in range(0,m,p if inv else 1):
            u,v=(t,1) if inv else (1,t)
            for g in range(m):
                xx,yy=g*u,g*v
                if vdef(yy,p)-vdef(xx,p)!=int(p==2):
                    continue
                if g:
                    fy=yy*(yy*yy-1)*(yy*yy-4)
                    fx=xx*(xx*xx-1)*(xx*xx-4)
                    val=(fy-2*fx)//g
                else:
                    val=4*(v-2*u)
                if val%m==0:
                    out.append([inv,t])
                    break
    return out


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--gp',default='gp')
    gp=ap.parse_args().gp
    data=json.loads(FIELD.read_text())
    basis=data['quotient_basis_masks']
    perm=[]
    for m in range(16):
        v=0
        for j,c in enumerate(basis):
            if m>>j&1:
                v^=c
        perm.append(v)
    d2=candidate_dirs(2,7)
    d3=candidate_dirs(3,4)
    src=HERE/'local.gp'
    to_gp=(f"basetheta={data['theta']};basepol={data['basis']};perclass={perm};\n"
           f"dirs2={d2};dirs3={d3};\n"+src.read_text())
    run=subprocess.run([gp,'-fq'],input=to_gp,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    parsed={s.split(' ',1)[0]:ast.literal_eval(s.split(' ',1)[1]) for s in run.stdout.splitlines() if s.startswith(('DYADIC','TRIADIC'))}
    rows={}
    for p,name,dirs in [(2,'DYADIC',d2),(3,'TRIADIC',d3)]:
        vals=parsed[name]
        assert [v[0] for v in vals]==dirs
        cases={j:[d[0] for d in vals if j in d[2]] for j in range(16)}
        rows[p]={'tested_directions':len(dirs),'number_of_stable_places':dict(sorted(collections.Counter(d[1] for d in vals).items())),
                 'cells_with_unresolved_places':[[d[0],d[1],d[2]] for d in vals if d[1]<max(x[1] for x in vals)],
                 'direction_counts_for_index':{j:len(dl) for j,dl in cases.items() if dl},
                 'admitted_indices':[j for j,dl in cases.items() if dl]}
    got=sorted(set(rows[2]['admitted_indices'])&set(rows[3]['admitted_indices']))
    assert got==[4,7]
    reported=[ast.literal_eval(s[6:].split(' JOINT ')[0]) for s in PRODUCER.read_text().splitlines() if s.startswith('LOCAL ')]
    for p,h,nd,ids in reported[:2]:
        assert rows[p]['tested_directions']==nd and rows[p]['admitted_indices']==ids
    print(json.dumps({'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (src,Path(__file__),FIELD,PRODUCER)},
                 'p_places':rows,'joint_indices':got,'joint_root_masks':[perm[j] for j in got]},indent=2))


if __name__=='__main__':
    main()
