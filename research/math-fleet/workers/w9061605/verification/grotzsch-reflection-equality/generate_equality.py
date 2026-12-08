"""Refine the 1,017 exceptional faces of the six-dimensional reflection certificate."""
from pathlib import Path
from fractions import Fraction
import base64,itertools,json,math,sys,zlib
from functools import lru_cache

GROUPS=[[0,1],[2,4],[3],[7,9],[5,6],[8],[10]]
GROUP=[next(i for i,g in enumerate(GROUPS) if v in g) for v in range(11)]
EDGES=[(j,(j+1)%5) for j in range(5)]+[(5+j,(j+s)%5) for j in range(5) for s in (-1,1)]+[(5+j,10) for j in range(5)]
NEIGH=[[a if b==i else b for a,b in EDGES if a==i or b==i] for i in range(11)]
INDS=[m for m in range(2048) if all(not(m>>a&1 and m>>b&1) for a,b in EDGES)]
MAXI=[m for m in INDS if not any(k!=m and k&m==m for k in INDS)]

@lru_cache(None)
def policies(p):
    den=4*sum(p)
    cap=tuple(4*p[g]//len(GROUPS[g]) for g in GROUP);assert sum(cap)==den
    saturated=sum((int(5*sum(cap[i] for i in range(11) if m>>i&1)==2*den)<<j) for j,m in enumerate(MAXI))
    v=[i for i,c in enumerate(cap) if c]; M=1<<len(v); wt=[0]*M;E=[0]*M
    local=[sum((1<<k) for k,u in enumerate(v) if u in NEIGH[i]) for i in v]
    bucket={}
    for m in range(M):
        if m:
            bit=m&-m;k=bit.bit_length()-1;before=m^bit
            wt[m]=wt[before]+cap[v[k]]; E[m]=E[before]+2*cap[v[k]]*wt[before&local[k]]
        r=den//2-wt[m]
        if r<0:continue
        for k,i in enumerate(v):
            if m>>k&1 or r>cap[i]:continue
            q=E[m]+2*r*wt[m&local[k]]
            if 25*q>den*den:continue
            x=[0]*11
            for k1,i1 in enumerate(v):
                if m>>k1&1:x[i1]=cap[i1]
            x[i]=r;x=tuple(x)
            if x not in bucket:bucket[x]=q
    assert bucket
    positive=any(q*25<den*den for q in bucket.values())
    opts=[]
    for x,q in sorted(bucket.items(),key=lambda it:(it[1],it[0])):
        if positive and 25*q==den*den:continue
        opts.append((x,tuple(sum(x[j] for j in N) for N in NEIGH),q))
    return den,saturated,positive,opts

@lru_cache(None)
def balanced(points):
    U={i for i in range(11) if any(p[GROUP[i]]>0 for p in points)}
    classes={}
    for v in U:classes.setdefault(tuple(i for i in sorted(U) if i in NEIGH[v]),[]).append(v)
    F=list(classes.values())
    if len(F)!=5 or not all(sum(b[0] in NEIGH[a[0]] for b in F)==2 for a in F):return False
    if any(any(((y in NEIGH[x])!=(b[0] in NEIGH[a[0]])) for x in a for y in b) for a in F for b in F):return False
    return all(5*sum(2*p[GROUP[x]]//len(GROUPS[GROUP[x]]) for x in a)==2*sum(p) for p in points for a in F)
def solve(P):
    data=[policies(p) for p in P];calls=0; chosen={}
    def valid_tight():
        sharp=[i for i in chosen if not data[i][2]]
        for l in range(1,len(sharp)+1):
            for S in itertools.combinations(sharp,l):
                ind=(1<<len(MAXI))-1
                for i in S:ind&=data[i][1]
                if not all(cross(i,chosen[i],j,chosen[j])==0 for i,j in itertools.combinations(S,2)):continue
                if not ind or not balanced(tuple(P[i] for i in S)):return False
        return True
    def cross(i,a,j,b):return data[i][0]*data[j][0]-25*sum(u*v for u,v in zip(a[0],b[1]))
    def back(rem):
        nonlocal calls
        if not rem:return valid_tight()
        calls+=1
        if calls>18000:return False
        rem=sorted(rem,key=lambda r:len(r[1]));i,options=rem[0]
        for a in options:
            if calls>18000:break
            new=[];possible=True
            for j,opts in rem[1:]:
                vals=[b for b in opts if cross(i,a,j,b)>=0]
                if not vals:possible=False;break
                new.append((j,vals))
            if possible:
                chosen[i]=a
                if valid_tight() and back(new):return True
                del chosen[i]
        return False
    for cap in (32,192,100000):
        chosen.clear();calls=0
        if back([(i,opts[:cap]) for i,(_d,sat,_pos,opts) in enumerate(data)]):
            return [chosen[i][0] for i in range(len(P))]
    return None

def midpoint(p,q):
    a,b=sum(p),sum(q);r=[b*x+a*y for x,y in zip(p,q)];g=math.gcd(*r);return tuple(x//g for x in r)
def generate(packet):
    P=[tuple(p) for p in packet['vertices']];faces=packet['faces'];bank=[];lookup={};trees=[];stats={'leaves':0,'splits':0,'depth':0}; failed=[]
    for index,face in enumerate(faces):
        root=[P[i] for i in face]; tree=[]
        def visit(ps,depth):
            h=solve(ps)
            if h:
                sel=[]
                for x in h:
                    if x not in lookup:lookup[x]=len(bank);bank.append(x)
                    sel.append(lookup[x])
                tree.append(sel);stats['leaves']+=1;stats['depth']=max(depth,stats['depth']);return True
            if depth>=14:return False
            opts=[(sum((Fraction(p[k],sum(p))-Fraction(q[k],sum(q)))**2 for k in range(7)),a,b) for a,p in enumerate(ps) for b,q in enumerate(ps) if a<b]
            _,a,b=max(opts);m=midpoint(ps[a],ps[b]);code=-1-4*a-b;tree.append(code);stats['splits']+=1
            left=ps.copy();left[b]=m;right=ps.copy();right[a]=m
            return visit(left,depth+1) and visit(right,depth+1)
        if not visit(root,0):failed.append(index);tree=[]
        trees.append(tree)
    out={'faces':faces,'vertices':P,'bank':bank,'trees':trees,'failed':failed}
    raw=zlib.compress(json.dumps(out,separators=(',',':')).encode(),9)
    return raw,{**stats,'faces':len(faces),'failed':failed,'halves':len(bank),'distinct_corners':policies.cache_info().currsize}

if __name__=='__main__':
    packet=json.loads(Path(sys.argv[1]).read_bytes()); raw,summary=generate(packet)
    assert not summary['failed'];Path(sys.argv[2]).write_bytes(raw);print(json.dumps(summary))
