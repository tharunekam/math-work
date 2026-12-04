"""Exact discovery from intersections of Harborth seed bisectors."""
from itertools import combinations,product
from pathlib import Path
import sympy as s,json,collections
from circular_patterns import invariant
base=Path(__file__).parent;K=s.QQ.algebraic_field(s.sqrt(3));a=K.from_sympy((s.sqrt(3)-1)/2);z=K.zero;o=K.one
P=[(o,z),(-o,z),(z,o),(z,-o)]+[(u*a,v*a)for u,v in product([-1,1],repeat=2)]
def d(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
old={d(p,q)for p,q in combinations(P,2)}
lines=collections.Counter()
for p,q in combinations(P,2):
 A=p[0]-q[0];B=p[1]-q[1];C=(d(p,(z,z))-d(q,(z,z)))/K(2);v=A or B;lines[A/v,B/v,C/v]+=1
candidate={(z,z)}
for (A,B,C),(D,E,F) in combinations(lines,2):
 de=A*E-B*D
 if de:candidate.add(((C*E-B*F)/de,(A*F-C*D)/de))
candidate-=set(P)
good={q for q in candidate if len(old|{d(q,p)for p in P})<=6}
# Include previously found algebraic axial sites lying in Q(sqrt(3)).
rows=json.loads((base/'harborth_axial.json').read_text())
for r in rows:
 for q in r['extra_points']:
  try:good.add(tuple(K.from_sympy(s.sympify(v))for v in q))
  except Exception:pass
knownrows=json.loads((base/'combined_with_pentagons.json').read_text())+rows;known={r['invariant']for r in knownrows};new=[]
for q,t in combinations(good,2):
 pts=P+[q,t];pal=[];m=[[0]*10 for _ in range(10)]
 for i in range(10):
  for j in range(i):
   v=d(pts[i],pts[j])
   if v not in pal:pal.append(v)
   m[i][j]=m[j][i]=pal.index(v)+1
 if len(pal)>6:continue
 key=invariant(m)
 if key in known:continue
 known.add(key);new.append({'family':'harborth_bisector_intersections','extra_points':[[str(K.to_sympy(v))for v in p]for p in [q,t]],'matrix':m,'palette':[str(K.to_sympy(v))for v in pal],'invariant':key})
(base/'harborth_bisectors.json').write_text(json.dumps(new,indent=2)+'\n')
(base/'reconstructed.json').write_text(json.dumps(knownrows+new,indent=2)+'\n')
print(json.dumps({'bisector_line_multiplicities':dict(collections.Counter(lines.values())),'intersection_candidates':len(candidate),'single_compatible_candidates':len(good),'new_patterns':len(new),'total':len(knownrows)+len(new)},indent=2))
