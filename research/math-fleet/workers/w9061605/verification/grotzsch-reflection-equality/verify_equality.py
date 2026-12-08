"""Independently check every exceptional Grötzsch face against the original exact packet."""
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import base64,hashlib,json,lzma,math,sys,zlib

edges=[(i,(i+1)%5) for i in range(5)]+[(i,5+(i+d)%5) for i in range(5) for d in (-1,1)]+[(10,i) for i in range(5,10)]
adj=[set(v for p in edges if i in p for v in p if v!=i) for i in range(11)]
groups=[[0,1],[2,4],[3],[7,9],[5,6],[8],[10]]
orbit=[next(g for g,s in enumerate(groups) if i in s) for i in range(11)]
inds=[m for m in range(1<<11) if all(not(m>>i&1 and m>>j&1) for i,j in edges)]
maxi=[m for m in inds if not any(m!=t and m&t==m for t in inds)]
assert len(inds)==103 and len(maxi)==16 and sum(map(len,adj))==40
def midpoint(p,q):
    raw=tuple(sum(p)*y+sum(q)*x for x,y in zip(p,q)); d=math.gcd(*raw);return tuple(x//d for x in raw)
def traverse(P,program,arity,leaf):
    def walk(P):
        key=next(program)
        if type(key)==list: assert len(P)==len(key);leaf(P,key);return
        i,j=divmod(-key-1,arity);assert 0<=i<j<len(P)
        v=midpoint(P[i],P[j]);a=list(P);a[j]=v;walk(a);b=list(P);b[i]=v;walk(b)
    walk(P);assert next(program,None) is None
def maximal_zero(gap):
    vertices=[i for i in range(len(gap)) if gap[i][i]==0]
    for k in range(1,len(vertices)+1):
        for S in combinations(vertices,k):
            if any(gap[i][j]!=0 for i,j in combinations(S,2)):continue
            if any(j not in S and all(gap[j][i]==0 for i in S) for j in vertices):continue
            yield S
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def deg(a):return tuple(sum(a[j] for j in ns) for ns in adj)
def recover(d):
    T=23040
    ids={};H=[];degrees=[];pairs={}
    @lru_cache(None)
    def pol(k,m):
        y=d['half_bank'][k];v=tuple(T*n//(12*m) for n in y)
        assert all(x*12*m==T*z for x,z in zip(v,y)) and sum(v)==T//2
        if v not in ids:ids[v]=len(H);H.append(v);degrees.append(deg(v))
        return ids[v]
    def gap(a,b):
        if a>b:a,b=b,a
        key=(a<<16)|b
        if key not in pairs:pairs[key]=T*T-25*dot(H[a],degrees[b])
        return pairs[key]
    faces=set();checked=0
    def leaf(P,K):
        nonlocal checked
        hs=[pol(k,sum(p)) for p,k in zip(P,K)];G=[[gap(h,t) for t in hs] for h in hs]
        assert min(map(min,G))>=0
        for S in maximal_zero(G):faces.add(tuple(sorted(P[i] for i in S)))
        checked+=1
    for root,tree in zip(d['simplices'],d['trees'],strict=True):
        traverse([tuple(d['vertices'][i]) for i in root],iter(tree),7,leaf)
    assert checked==114965 and len(faces)==1017
    return faces

def verify(original,patch):
    d=json.loads(lzma.decompress(original));assert d['groups']==groups and hashlib.sha256(original).hexdigest()=='77db2cb8a7cefc3c8d8723ddd2b080fe9970df92bd4e61da18d227e5c2dad748'
    faces=recover(d); q=json.loads(zlib.decompress(patch));assert not q['failed']
    vs=list(map(tuple,q['vertices']));lists=[[vs[i] for i in f] for f in q['faces']];assert len(lists)==len(faces) and set(tuple(sorted(f)) for f in lists)==faces
    pieces=0;tight=0;maxsize=0;badzero=0;badblowup=0;examples=[];small=None;sharps=set();extreme_faces=set()
    def leaf(P,K):
        nonlocal pieces,tight,maxsize,badzero,badblowup,small
        D=[4*sum(p) for p in P]; C=[tuple(4*p[g]//len(groups[g]) for g in orbit) for p in P];H=[q['bank'][k] for k in K]
        assert all(len(h)==11 and 2*sum(h)==v and sum(w)==v and all(0<=x<=y for x,y in zip(h,w)) for h,w,v in zip(H,C,D))
        G=[[Fraction(1,25)-Fraction(dot(a,deg(b)),D[i]*D[j]) for j,b in enumerate(H)] for i,a in enumerate(H)]
        assert min(map(min,G))>=0
        for row in G:
            for v in row:
                if v>0:small=v if small is None else min(small,v)
        for S in maximal_zero(G):
            tight+=1;maxsize=max(maxsize,len(S));sharps.update(P[i] for i in S);extreme_faces.add(tuple(sorted(P[i] for i in S)))
            assert any(all(5*sum(C[i][v] for v in range(11) if m>>v&1)==2*D[i] for i in S) for m in maxi)
            U={v for v in range(11) if any(C[i][v]>0 for i in S)};badzero+=len(U)==11
            # Quotient the union support by identical open neighborhoods. Each class
            # must be independent and every pair must be either complete or empty.
            classes={}
            for v in U:classes.setdefault(tuple(sorted(adj[v]&U)),set()).add(v)
            F=list(classes.values())
            block=all(all((w in adj[v])==(next(iter(B)) in adj[next(iter(A))]) for v in A for w in B) for A in F for B in F)
            cycle=(len(F)==5 and block and all(sum(next(iter(B)) in adj[next(iter(A))] for B in F)==2 for A in F))
            graph_sharp=cycle and all(5*sum(C[i][v] for v in A)==D[i] for i in S for A in F)
            badblowup+=not graph_sharp
            if not graph_sharp and len(examples)<3:examples.append([P[i] for i in S])
        pieces+=1
    for root,tree in zip(lists,q['trees'],strict=True):traverse(root,iter(tree),4,leaf)
    assert pieces==1050 and tight==166 and maxsize==2 and not badzero and not badblowup
    return {'original_tight_faces':len(faces),'patched_simplices':pieces,'distinct_selector_rows':len(q['bank']),
            'positive_gap_minimum':str(small),'maximal_zero_cliques':tight,'largest_final_zero_clique':maxsize,
            'distinct_final_tight_faces':len(extreme_faces),'distinct_final_tight_corners':len(sharps),
            'zero_cliques_without_saturated_independent_set':0,'zero_cliques_with_full_positive_support':badzero,
            'zero_cliques_without_balanced_C5_blowup_structure':badblowup,'examples_if_any':examples,
            'tight_distributions':sorted(sharps)}
if __name__=='__main__':
    if sys.argv[1]=='--faces':
        raw=Path(sys.argv[2]).read_bytes()
        assert hashlib.sha256(raw).hexdigest()=='77db2cb8a7cefc3c8d8723ddd2b080fe9970df92bd4e61da18d227e5c2dad748'
        faces=sorted(recover(json.loads(lzma.decompress(raw)))); vs=sorted({p for f in faces for p in f})
        index={p:i for i,p in enumerate(vs)}
        print(json.dumps({'vertices':vs,'faces':[[index[p] for p in f] for f in faces]},separators=(',',':')))
    else:
        a,b=[Path(v).read_bytes() for v in sys.argv[1:]]
        assert hashlib.sha256(b).hexdigest()=='e65479a6dbafc435df27ee926753ab66b19e90ec4ac9b9fe01cdfea82ed44dfd'
        print(json.dumps(verify(a,b),indent=2))
