"""Inspect the John Cremona ecdata minimal models from an exact intpts blob supplied on stdin."""
from fractions import Fraction as F
from collections import Counter
import ast,sys,json,math,hashlib
from gcd_cliques import compute
from pathlib import Path

def plus_x(p,q,b2):
 x,y=p;z,w=q
 if x==z:return None
 return F(w-y,z-x)**2-b2-x-z

def emit(f,out,mode,minimum=6):
 counts=Counter();top=[];examples=[];digest=hashlib.sha256();largest=0;found=[]
 for raw in f:
  digest.update(raw);counts['source_rows']+=1
  name,ai,pts=raw.decode().split();a1,a2,a3,a4,a6=map(int,ai[1:-1].split(','));xs=[4*int(x) for x in pts[1:-1].split(',') if x]
  if len(xs)<2:continue
  b2=a1*a1+4*a2;b4=a1*a3+2*a4;b6=a3*a3+4*a6
  def poly(z):return z*(z*(z+b2)+8*b4)+16*b6
  rs=[x for x in xs if poly(x)==0];
  if len(rs)<2:continue
  if len(rs)==2:rs.append(-b2-rs[0]-rs[1]);assert poly(rs[-1])==0
  assert len(set(rs))==3
  counts['full_torsion_seen_by_two_integral_roots']+=1
  ps=[(x,math.isqrt(poly(x))) for x in xs if poly(x)!=0]
  if not ps:continue
  assert all(y*y==poly(x) for x,y in ps)
  points=set(F(x) for x in xs)
  if mode=='pair':
   for i,(x,y) in enumerate(ps):
    if y:points.add(F(3*x*x+2*b2*x+8*b4,2*y)**2-b2-2*x)
    for z,w in ps[:i]:
     points.add(plus_x((x,y),(z,w),b2));points.add(plus_x((x,y),(z,-w),b2))
  if len(points-set(rs))<minimum-1:continue
  counts['curves_entering_charts']+=1;counts['finite_point_occurrences']+=len(points)
  rep=compute([],points,roots=rs,minimum=minimum)
  for chart in rep['charts']:
   counts['oriented_charts']+=1;counts['qualifying_cliques']+=chart['nodes'][-1];counts['capped_gcd']+=len(chart['unsearched_large']);counts['verified_six_models']+=sum(len(row['x'])>=6 for row in chart['found']);counts['verified_model_occurrences']+=len(chart['found'])
   if chart['nodes'][-1] and len(examples)<15:examples.append({'source':name,'roots4':rs,'points':len(points),'pole':chart['pole'],'sign':chart['sign'],'cliques':chart['nodes'][-1]})
   if chart['found']:found.append({'source':name,'chart':chart})
  largest=max(largest,len(points))
 data={'source':'JohnCremona/ecdata commit 6fedd3ab463a70e52061ebc0b04832ad19fd2e01 Table Seven','mode':mode,'minimum':minimum,'content_sha256':digest.hexdigest(),'counts':dict(counts),'largest_point_pool':largest,'example_cliques':examples,'found':found}
 Path(out).write_text(json.dumps(data,indent=2)+'\n');print(data['counts'],'largest',largest,'verified',len(found))

if __name__=='__main__':emit(sys.stdin.buffer,sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 6)
