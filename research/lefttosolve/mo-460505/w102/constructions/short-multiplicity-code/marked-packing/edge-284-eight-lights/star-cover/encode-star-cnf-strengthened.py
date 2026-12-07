"""An independent Boolean formulation of the five simultaneous maximum stars."""
from collections import defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import tempfile
from importlib import util

spec=util.spec_from_file_location('geometry',Path(__file__).with_name('verify-core-pivots.py'));geo=util.module_from_spec(spec);spec.loader.exec_module(geo)
p=argparse.ArgumentParser()
p.add_argument('quad_file');p.add_argument('dimacs');p.add_argument('--require-first',type=int)
args=p.parse_args()
data=Path(args.quad_file).read_text().splitlines()
i,z,count,_=data[-1].split();i,z,count=map(int,(i,z,count))
quads=[tuple(map(int,l.split()[1:])) for l in data[:-1]]
assert all(l.startswith('Q ') for l in data[:-1]) and len(quads)==count and len(set(quads))==count
core,initial,original_extra=list(geo.roots())[i];fixed=set(core);high=core[:5]
additional=sorted({a for h,*mate in quads for a in mate}-fixed)
currently_covered=[set().union(*(b for b in initial if m in b)) for m in high]
class CNF:
 def __init__(self,file):
    self.file=file;self.variables=0;self.clauses=0
 def v(self):
    self.variables+=1
    return self.variables
 def add(self,*literals):
    self.file.write(' '.join(map(str,literals))+' 0\n');self.clauses+=1
 def at_most_one(self,lst):
    if len(lst)<2:return
    if len(lst)<=5:
     for a,b in combinations(lst,2):self.add(-a,-b)
     return
    side=isqrt(len(lst))+1
    row=[self.v() for _ in range((len(lst)+side-1)//side)]
    col=[self.v() for _ in range(side)]
    for j,a in enumerate(lst):self.add(-a,row[j//side]);self.add(-a,col[j%side])
    self.at_most_one(row);self.at_most_one(col)
 def exact(self,lst,k):
    fixedTrue=self.v();self.add(fixedTrue)
    old=[fixedTrue]+[-fixedTrue]*(k+1)
    for x in lst:
     new=[fixedTrue]
     for j in range(1,k+2):
      u=self.v();a,b=old[j],old[j-1]
      # u <=> a or (b and x).
      self.add(-a,u);self.add(-b,-x,u);self.add(-u,a,b);self.add(-u,a,x);new.append(u)
     old=new
    self.add(old[k]);self.add(-old[k+1])
with tempfile.TemporaryFile(mode='w+',encoding='ascii') as body:
 c=CNF(body);s={a:c.v() for a in additional};is_quad=[c.v() for _ in quads]
 by_pair=defaultdict(list);ordinary=defaultdict(list)
 for k,(h,*m) in enumerate(quads):
    q=is_quad[k];points=[high[h],*m]
    nonshort=set().union(*(geo.other(a,b) for a,b in combinations(points,2)))
    assert len(nonshort)==9 and nonshort.isdisjoint(points)
    for v in nonshort:ordinary[v].append(q)
    for v in m:
     by_pair[h,v].append(q)
     if v in s:c.add(-q,s[v])
 for h,m in enumerate(high):
    for v in sorted(fixed-set(high)-currently_covered[h]):
     row=by_pair[h,v];c.add(*row);c.at_most_one(row)
    for v in additional:
     row=by_pair[h,v];c.add(-s[v],*row);c.at_most_one(row)
 occupied={}
 for v,row in sorted(ordinary.items()):
    c.at_most_one(row);t=c.v();occupied[v]=t
    for q in row:c.add(-q,t)
    if v in s:c.add(-s[v],-t)
 for v in additional:
    for t in geo.other(v,z):
     if t in occupied:c.add(-s[v],-occupied[t])

 # Each compulsory maximum/extra secant already has a unique nonpivot owner.
 typed=defaultdict(list)
 for j,(h,*m) in enumerate(quads):
    pts=[high[h],*m]
    for t in set().union(*(geo.other(x,y) for x,y in combinations(pts,2))):typed[t,h].append(is_quad[j])
 typed_flag={}
 for position,values in typed.items():
    flag=c.v();typed_flag[position]=flag
    for q in values:c.add(-q,flag)
 for x in additional:
    for j,h in enumerate(high):
     for t in geo.other(h,x):
      for k in range(5):
       if j!=k and (t,k) in typed_flag:c.add(-s[x],-typed_flag[t,k])
 guards={}
 for x in additional:
    zordinary=geo.other(x,z);rays={t:5 for t in zordinary}
    for j,h in enumerate(high):
     for t in geo.other(h,x):
      assert t not in rays;rays[t]=j
    guards[x]=rays
 for x,y in combinations(additional,2):
    if any(t in guards[y] and guards[y][t]!=j for t,j in guards[x].items()):c.add(-s[x],-s[y])
 c.exact(list(s.values()),17)
 # The selected optional points together with the fixed core and pivot form a cap.
 known=fixed|{z};all_short=sorted(known|set(additional))
 for ia,a in enumerate(all_short):
    for b in all_short[ia+1:]:
     for t in geo.other(a,b):
      if t>b and (t in known or t in s):
       c.add(*(-s[x] for x in (a,b,t) if x in s))
 if args.require_first is not None:c.add(is_quad[args.require_first])
 output=Path(args.dimacs)
 with open(output,'w',encoding='ascii') as out:
    out.write(f'p cnf {c.variables} {c.clauses}\n');body.seek(0);shutil.copyfileobj(body,out)
 print(json.dumps({'case':i,'pivot':z,'quadruples':count,'optional_points':len(additional),'variables':c.variables,'clauses':c.clauses,'dimacs_sha256':hashlib.sha256(output.read_bytes()).hexdigest()}))
