"""Test coexisting old-two and old-one Harborth extension sites at a 12-distance budget.
Use the frozen exhaustive 144 old-two coordinates and exact 18 signed-radical pools.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys
from mpmath import iv
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'theory'))
import harborth_old_hits as H
from zero_one import disjoint
iv.dps=60
rt=iv.sqrt(3)
def value(x):return iv.mpf(x[0])+x[1]*rt
def spec(t):
    c,e,u,g=t;return (value(c)+value(e)*iv.sqrt(value(u)))/value(g)
S=[tuple(map(value,p)) for p in H.S];D=[value(a) for a in H.D]
def sub(p,q):return p[0]-q[0],p[1]-q[1]
def sq(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def intersections(i,j,a,b):
    s=S[i];v=sub(S[j],s);g=sq(S[j],s);X=g+a-b;u=4*g*a-X**2
    if u.b<0:return
    root=iv.sqrt(u) if u.a>=0 else iv.sqrt(iv.mpf([0,u.b]))
    for sg in (-1,1):yield sg,(s[0]+(X*v[0]-sg*root*v[1])/(2*g),s[1]+(X*v[1]+sg*root*v[0])/(2*g))

def branch_dictionary(candidates,group,indices):
    keys=set()
    for k in indices:
        row=candidates[k];i,j=row['anchors'];q=dict(intersections(i,j,value(row['a']),value(row['b'])))[row['epsilon']]
        for h,c in row['hits']:
            if h not in (0,4):continue
            for l in range(8):
                if l==h:continue
                for p,tr in enumerate(group):
                    if not H.same_value(row['spectrum'][l],tr):continue
                    w=det(sub(S[l],S[h]),sub(q,S[h]));assert w.a>0 or w.b<0
                    keys.add((h,l,H.D.index(c),p,1 if w.a>0 else -1))
    return keys

def run():
    alltwo,s=H.enumerate_sites();groups=H.group_spectra(alltwo);assert len(alltwo)==144 and len(groups)==18
    counts=Counter();unresolved=[];per_pool=[]
    for gi,(group,ids) in enumerate(groups):
        B=[spec(z) for z in group];assert len(B)==6 and all(disjoint(x,y) for x,y in combinations(B,2))
        known=branch_dictionary(alltwo,group,ids);stats=Counter()
        for i in (0,4):
            for j in range(8):
                if i==j:continue
                for k,a in enumerate(D):
                    for l,b in enumerate(B):
                        for sg,q in intersections(i,j,a,b):
                            stats['positive_or_boundary_intersections']+=1
                            if (i,j,k,l,sg) in known:
                                stats['exactly_preexisting_two_old_branch']+=1;continue
                            pinned=[sq(q,s) for s in S];hits=sum(any(not disjoint(z,w) for w in pinned) for z in B)
                            if hits>=5:unresolved.append((gi,i,j,k,l,sg,hits,[float(t.mid) for t in q]))
                            else:stats['less_than_five_possible_pool_matches']+=1
        counts.update(stats);per_pool.append({'pool':gi,**stats})
    return {'decimal_precision':iv.dps,'counts':dict(counts),'per_pool':per_pool,'unresolved':unresolved}
if __name__=='__main__':print(json.dumps(run(),indent=2))
