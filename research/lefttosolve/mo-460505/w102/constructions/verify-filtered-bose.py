"""Independent checker for the guarded host fragment. Writes signed ternary defect data."""
import ctypes as C,json,os,sys
from itertools import combinations
from pathlib import Path
root=Path(__file__).parent
hostfile=Path(sys.argv[1]) if len(sys.argv)>1 else root/'filtered-bose-hosts-5.json'
hosts=json.loads(hostfile.read_text());source=json.loads((root/hosts['base']).read_text())
zero=(0,)*7;s=(0,)*6+(1,)
def plus(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def minus(a,b):return tuple((x-y)%3 for x,y in zip(a,b))
def neg(a):return minus(zero,a)
def norm(a):return min(a,neg(a))
def id(a):return sum(x*3**j for j,x in enumerate(reversed(a)))
def line(a,b):return {norm(a),norm(b),norm(plus(a,b)),norm(minus(a,b))}
D={s:zero,neg(s):zero};hs={s};allplanes=[]
def assign(group,val):
 for v in group:
  for a in (v,neg(v)):
   assert D.setdefault(a,val)==val
for A,B,C0 in source['long_orbit_seeds']:
 a,b,c=tuple(A),tuple(B),tuple(C0);assign({norm(minus(x,y))for x,y in combinations((a,b,c),2)},plus(plus(a,b),c))
for rec in hosts['hosts']:
 a=tuple(rec['vertex_a']);v=tuple(rec['vertex_v']);tr=source['long_orbit_seeds'][rec['orbit']];h=norm(plus(plus(tr[0],tr[1]),tr[2]));sg=rec['signs'];L=line(h,v);H=L|{a}|set().union(*(line(x,a)for x in L));g1=line(h,a);g2=line(a,v);short=H-(L|g1|g2);
 assert len(H)==13 and len(short)==4 and all(len(H&P)<=1 for P in allplanes);allplanes.append(H);hs|=short
 assign(g1-{a},neg(a)if sg[0]else a);assign(g2-{v},neg(v)if sg[1]else v);assign(short,zero)
assert all((line(a,b)&hs)=={a,b}for a,b in combinations(hs,2))
def join(x,y):return x if x==y else plus(neg(plus(x,y)),D[minus(x,y)])
Q=sorted(tuple(a)+(j,)for a in source['sidon_rows']for j in range(3))
sets=[Q]+[[zero]+[z for a in sorted(h)for z in (a,neg(a))]for h in allplanes]
for model in sets:
 ix={z:k for k,z in enumerate(model)}; J=[[ix[join(a,b)]for b in model]for a in model];
 for a,b,c in combinations(range(27),3):
  pts=[a,b,c];seen=set(pts)
  for i,x in enumerate(pts):
   for y in pts[:i]:
    z=J[x][y]
    if z not in seen:seen.add(z);pts.append(z)
  assert len(pts)==(3 if J[a][b]==c else 27)
cd=(C.c_short*2187)(*([-1]*2187));w=(C.c_int*3)()
for a,b in D.items():cd[id(a)]=id(b)
l=C.CDLL(os.environ.get('BOSE_HULL_LIBRARY','/tmp/check-partial-hulls.so'));l.check_partial.argtypes=[C.POINTER(C.c_short),C.POINTER(C.c_int)];assert l.check_partial(cd,w)==0
if len(sys.argv)>2:Path(sys.argv[2]).write_text(''.join(f'{id(a)} {id(b)}\n'for a,b in sorted(D.items())))
print(json.dumps({'source':hostfile.name,'assigned_directions':len(D)//2,'unassigned_directions':1093-len(D)//2,'vector_hosts':len(allplanes),'prescribed_shorts':len(hs),'certified_27_point_plane_cosets':729+81*len(allplanes),'every_triangle_class_passes_forced_join_test':True,'theorem_complete':False},indent=2))
