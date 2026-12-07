import csv,math,json,itertools,hashlib,base64,gzip
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
def square(x):
 if x<0:return None
 a=math.isqrt(x.numerator);b=math.isqrt(x.denominator)
 return Q(a,b) if a*a==x.numerator and b*b==x.denominator else None
def shape(abc):
 a,b,c=abc;roots=sorted([-b*c,-a*c,-a*b]);p,q=roots[1]-roots[0],roots[2]-roots[0]
 rat=p/q;return rat,roots[0],q
def run():
 text=Path('rstation-P41-sextuples.csv').read_text();lines=csv.DictReader(text.splitlines());tuples=[];checks=0
 for row in lines:
  r=tuple(sorted(Q(x) for x in row['entries'].split()));assert len(r)==len(set(r))==6 and all(r)
  for a,b in itertools.combinations(r,2):assert square(a*b+1)!=None;checks+=1
  tuples.append(r)
 assert len(tuples)==4340 and len(set(tuples))==4340
 original={}
 for abc in json.loads(Path('rstation-original381.json').read_text()):
  a=tuple(map(Q,abc));key,e,g=shape(a);original.setdefault(key,[]).append(g)
 seen=defaultdict(list);out=[];overlap=0;source=0;eligible=0;named=0;hits={};components=Counter()
 for tid,six in enumerate(tuples):
  for idx in itertools.combinations(range(6),3):
   source+=1;abc=[six[i] for i in idx];key,e,g=shape(abc)
   if any(square(g/s) is not None for s in original.get(key,[])):overlap+=1
   a,b,c=abc;lead=a*b*c;xs=[Q(0)]+[six[i] for i in range(6) if i not in idx];pts=[]
   for x in xs:
    val=math.prod(1+k*x for k in abc);y=square(val);assert y is not None
    Z=(lead*x-e)/g;Y=lead*y/g
    assert Y*Y==g*Z*(Z-key)*(Z-1)
    pts.append([Z,Y])
   known={}
   for Z,Y in pts:
    if Z>2:eligible+=1
    if Y:known[Z]=Y
   components[sum(x>1 for x,y in pts)]+=1
   # only test named positive-component origins, all positive integral normalizations
   coords=set(known)
   for O in coords:
    if O<=1:continue
    coeff=[1/(O-r) for r in (0,key,1)];den=math.lcm(*(r.denominator for r in coeff));A=[int(den*r) for r in coeff];common=math.gcd(*A);slope=Q(den,common);AA=tuple(i//common for i in A);marks=[]
    for Z in coords:
     X=(Z-O)/slope
     if X.denominator==1 and X>0:
      yy=square(math.prod(1+k*X for k in AA));assert yy is not None and yy.denominator==1
      marks.append([int(X),int(yy)])
    named+=1
    if marks:hits[AA]=sorted(set(tuple(x) for x in hits.get(AA,[])).union(map(tuple,marks)))
   # merge twists with rational-square ratio, preserving generators at true scale
   rs=seen[key];at=None;sgn=None
   for j in rs:
    base=Q(out[j]['scale']);t=square(g/base)
    if t is not None:at=j;sgn=t;break
   if at is None:
    at=len(out);sgn=Q(1);rs.append(at);out.append({'p':str(key),'scale':str(g),'sources':[],'points':{}})
   rec=out[at];rec['sources'].append([tid,list(idx)])
   for Z,Y in pts:
    rec['points'][str(Z)]=str(Y/sgn)
 for r in out:r['points']=sorted([[x,y] for x,y in r['points'].items()],key=lambda a:Q(a[0]))
 matches=[{'curve':i,'sources':r['sources']} for i,r in enumerate(out) if any(square(Q(r['scale'])/s) is not None for s in original.get(Q(r['p']),[]))]
 summary={'sextuples':len(tuples),'direct_pair_checks':checks,'coefficient_triples':source,'original381_overlapping_triples':overlap,'original381_overlapping_curves':len(matches),'original381_matches':matches,'distinct_curves':len(out),'eligible_named_visits':eligible,'named_origin_tests':named,'component_counts':dict(sorted(components.items())),'marked_models':[[a,h] for a,h in sorted(hits.items())]}
 Path('rstation-sextuple-audit.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
 with open('rstation-sextuple-curves.jsonl','w') as f:
  for r in out:f.write(json.dumps(r,separators=(',',':'))+'\n')
 print(summary,flush=True)
if __name__=='__main__':run()
