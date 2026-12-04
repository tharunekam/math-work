"""Replay the mod-four obstruction for the coefficient-six root class 40."""
import argparse
import ast
from fractions import Fraction
from functools import reduce
from itertools import product
import json
from operator import xor
from pathlib import Path
import subprocess
import sys

from cells7 import D, ev, getcells


here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--gp',default='gp')
args=parser.parse_args()


def run(command,name):
    p=subprocess.run(command,cwd=here,capture_output=True,check=True)
    assert not p.stderr,p.stderr.decode()
    assert p.stdout==(here/name).read_bytes(),name
    return p.stdout.decode().splitlines()


def fd(x):
    return x*(x*x-1)*(x*x-4)


def spin(n):
    return (n%4,(n//16)%4)


rank=run([args.gp,'-fq','-s','512M','../../next-ratio/fields.gp','../../next-ratio/local.gp','rank.gp','classes.gp'],'rank.txt')
assert any(s.startswith('LOCALJ [3, [2, 1, 1, 2], 2, 2,') for s in rank)
directions=[s for s in rank if s.startswith('DIRECTION')]
masks=[21,2,58,5,57]
for s,t,z,m in zip(directions,('-1','1','-2','2','-1/2','4/3'),('21','15','6','42','141/8','14'),masks+[43],strict=True):
    assert s.startswith(f'DIRECTION [{t}, {z}, [{m},')
assert len({reduce(xor,[n*g for n,g in zip(v,masks)]) for v in product(range(2),repeat=5)})==32
assert 'LOCAL [1, 6, 5, 2, 27, [0, 3, 40, 43]]' in rank
run([sys.executable,'ternary.py'],'ternary.json')
cells=getcells(7)
assert (here/'cells7.gp').read_text()=='listOdd='+str([list(c) for c in cells])+';\n'
# D/(t+1)^2 mod 7 is the nonsingular elliptic normalization.
quartic=[2,1,3,1,2]
for t in range(7):
    assert ev(D,t)%7==ev(quartic,t)*(t+1)**2%7
sq=[k*k%7 for k in range(7)]
assert ev(quartic,-1)%7 not in sq
assert sq.count(quartic[-1]%7)+sum(sq.count(ev(quartic,t)%7) for t in range(7))==12
seven=run([args.gp,'-fq','-s','512M','seventh.gp'],'seventh.txt')
group=ast.literal_eval(seven[0][6:])
assert group==[7,2,64,64,[[16,0],[4,4],[1,22],[1,36],[1,22],[1,12]],[1,16,22,36,22,12]]
data=[ast.literal_eval(s[5:]) for s in seven if s.startswith('CELL ')]
assert [tuple(c) for c,_ in data]==cells and len(cells)==14
allowed={spin(n) for _,n in data}
cols=[spin(n) for n in group[-1]]
counts={m:[0,0,0,0] for m in (0,3,40,43)}
survive={m:[] for m in counts}
for v in product(range(4),repeat=6):
    m=reduce(xor,[(n%2)*g for n,g in zip(v,masks)])
    if m not in counts:continue
    at3=(v[0]-v[3])%4==0 and (v[1]+v[2]-v[4])%4==0
    image=tuple(sum(n*col[k] for n,col in zip(v,cols))%4 for k in range(2))
    at7=image in allowed
    for i,b in enumerate((True,at3,at7,at3 and at7)):counts[m][i]+=int(b)
    if at3 and at7:survive[m].append([v,image])
assert counts[40]==[128,32,64,0] and not survive[40]
assert all(counts[m][-1]==32 for m in (0,3,43))
by_cell={tuple(c):spin(n) for c,n in data}
zero=by_cell[1,1,0,3]
assert zero==(0,0) and [[0]*6,list(zero)]==[list(z) for z in survive[0][0]]
t=Fraction(4,3); z=2*(t**5-6)*9-5*(t**3-6)
assert fd(4)==6*fd(3) and z==-14
cell=(0,2,4*pow(3,-1,49)%49,int(z)%49); image=by_cell[cell]
control=next(v for v,w in survive[43] if w==image)
print(json.dumps({'genus_two_rank':6,'true_selmer_dimension':6,'admitted_masks_before_7':[0,3,40,43],
                  'at_7_mod4_columns':cols,'at_7_allowed':sorted(allowed),
                  'counts_total_3_7_joint':counts,'overlap_control':{'centers':[3,4],'mask':43,'signed_ordinate':int(z),'7_cell':cell,'compatible_vector':control},
                  'zero_grid_control':{'centers':[0,2],'mask':0,'image_at_7':zero}},indent=2))
