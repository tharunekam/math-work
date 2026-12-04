"""Exact bisector saturation certificate for the eight Harborth points.
Pairs (a,b) denote a+b*sqrt(3). Coordinates are twice the usual H8 model.
The conclusion is restricted to sets containing a similar copy of H8.
"""
import hashlib,itertools,json,pathlib

def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x,y):return x[0]-y[0],x[1]-y[1]
def times(x,y):return x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def norm(v):return plus(times(v[0],v[0]),times(v[1],v[1]))
def diff(p,q):return minus(p[0],q[0]),minus(p[1],q[1])
def determinant(v,w):return minus(times(v[0],w[1]),times(v[1],w[0]))

P=[((0,0),(0,0)),((2,0),(0,0)),((2,0),(2,0)),((0,0),(2,0)),
   ((1,0),(0,-1)),((2,1),(1,0)),((1,0),(2,1)),((0,-1),(1,0))]
pairs=list(itertools.combinations(range(8),2))
sq={(i,j):norm(diff(P[i],P[j])) for i,j in pairs}
def distance(i,j):return (0,0) if i==j else sq[tuple(sorted((i,j)))]
collinear=[t for t in itertools.combinations(range(8),3)
           if determinant(diff(P[t[1]],P[t[0]]),diff(P[t[2]],P[t[0]]))==(0,0)]
rows=[{'base':[i,j],'equidistant_seed_points':[p for p in range(8)
      if distance(p,i)==distance(p,j)]} for i,j in pairs]
assert len(set(P))==8 and not collinear
assert all(len(r['equidistant_seed_points'])==2 for r in rows)
print(json.dumps({'assertions_passed':True,'coordinate_scale':2,'points':P,
  'squared_distance_palette':sorted(set(sq.values())), 'collinear_triples':collinear,
  'bisector_rows':rows,'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()},indent=2))
