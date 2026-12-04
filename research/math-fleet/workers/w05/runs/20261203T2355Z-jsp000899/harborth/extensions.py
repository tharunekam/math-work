"""Discovery screen for <=7-distance extensions of fixed Harborth H8.

All generated geometric coordinates here are floating point. Results are
candidate discovery only, not an exact proof. Each possible extension must
lie on a seed bisector and a seed palette circle, or two seed bisectors.
"""
import itertools, json, math, time
import numpy as np

TOL=1e-7
rt=math.sqrt(3)
A=np.array([(0,0),(1,0),(1,1),(0,1),(.5,-rt/2),(1+rt/2,.5),(.5,1+rt/2),(-rt/2,.5)],float)
D=np.array([1,2,2+rt,4+2*rt])
pairs=list(itertools.combinations(range(8),2))
lines=[]
for i,j in pairs:
    v=A[j]-A[i]; v=v/np.linalg.norm(v)
    c=np.dot(v,(A[i]+A[j])/2)
    if v[0]<-TOL or abs(v[0])<TOL and v[1]<0: v=-v;c=-c
    if not any(np.linalg.norm(v-w)<TOL and abs(c-e)<TOL for w,e in lines): lines.append((v,c))
raw=[]
for (v,c),(w,e) in itertools.combinations(lines,2):
    mat=np.array([v,w])
    if abs(np.linalg.det(mat))>TOL:raw.append((np.linalg.solve(mat,np.array([c,e])),('bisectors',)))
for li,(v,c) in enumerate(lines):
    perp=np.array([-v[1],v[0]])
    for ai,a in enumerate(A):
        delta=c-np.dot(v,a); foot=a+delta*v
        for di,d in enumerate(D):
            rem=d-delta*delta
            if rem>=-TOL:
                for s in [-1,1]:raw.append((foot+s*math.sqrt(max(rem,0))*perp,('circle',li,ai,di,s)))

def close(a,b):return abs(a-b)<TOL*max(1,abs(a),abs(b))
def unique(vals):
    out=[]
    for x in sorted(vals):
        if not out or not close(x,out[-1]):out.append(float(x))
    return out

good=[]; seen=set(); noncollinear=0
for q,why in raw:
    key=tuple(np.round(q,8))
    if key in seen:continue
    seen.add(key)
    if min(np.linalg.norm(q-A,axis=1))<TOL:continue
    if any(abs(np.cross(A[j]-A[i],q-A[i]))<TOL for i,j in pairs):continue
    noncollinear+=1
    ds=np.sum((q-A)**2,axis=1)
    novel=unique([d for d in ds if not any(close(d,e) for e in D)])
    if len(novel)<=3:
        good.append({'q':q.tolist(),'new_squared_distances':novel,'provenance':why})

print(json.dumps({'method':'floating point discovery only','seed':'Harborth H8',
    'bisector_lines':len(lines),'raw_intersections':len(raw),'unique_intersections':len(seen),
    'noncollinear_candidates':noncollinear,'extensions':good},indent=2))
