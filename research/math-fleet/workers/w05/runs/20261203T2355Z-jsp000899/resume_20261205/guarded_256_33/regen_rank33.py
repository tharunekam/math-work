"""Read-only regeneration of W05 rank inputs from all 13-bit masks.
No imports from production rank enumerator. Uses the previously reviewed
geometric rank constraints, not a new proof of those constraints.
"""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
from hashlib import sha256,sha1
N=13
V=range(N)
D=tuple((i,t) for i in V for t in range(1,7))
I={d:i for i,d in enumerate(D)}
def edge(a,b):return tuple(sorted((a%N,b%N)))
def chord(a,b):
    t=(b-a)%N
    return I[a,t] if t<=6 else I[b,N-t]
def incidence(J,K):
    E={edge(i,i+6) for i in V if (i-6)%N not in J}|{edge(i,i+5) for i in J if i not in K}
    adj=[sorted((b if a==i else a for a,b in E if i in (a,b)), key=lambda j:(j-i)%N) for i in V]
    return E,adj
def sizes(adj):
    pending=set(V);res=[]
    while pending:
        q=[pending.pop()]
        for u in q:
            for v in adj[u]:
                if v in pending:pending.remove(v);q.append(v)
        res.append(len(q))
    return tuple(sorted(res))
def canonical(J,K):
    return min((tuple(sorted((s*i+r)%N for i in J)),tuple(sorted((s*i+r)%N for i in K))) for s in (-1,1) for r in V)
def keys():
    wanted={part:set() for part in [(2,5,6),(3,4,6),(3,5,5),(4,4,5)]}
    for m in range(1<<N):
        J=tuple(i for i in V if m>>i&1)
        if any((i-6)%N in J for i in J):continue
        for K in combinations(J,3):
            s=sizes(incidence(J,K)[1])
            if s in wanted:wanted[s].add(canonical(J,K))
    return wanted

def rank_words(J,K):
    E,ns=incidence(J,K);par={};arc={};A=[];F=[];G=[]
    for c,fan in enumerate(ns):
        for p,u in enumerate(fan):
            arc[c,u,u]=()
            if p+1<len(fan):
                assert fan[p+1]==(u+1)%N and u not in par
                par[u]=c
            for q in range(p+1,len(fan)):
                v=fan[q]; a=tuple(fan[p:q]);arc[c,u,v]=arc[c,v,u]=a
                A.append((chord(u,v),a))
    for i in V:
        a=(i-1)%N
        if a in par and i in par:F.append((chord(a,(i+1)%N),a,i,arc[i,par[a],par[i]]))
    for u,v in E:
        for p in ns[u]:
            for q in ns[v]:
                if p!=v and q!=u:G.append((chord(p,q),arc[u,p,v],arc[v,q,u]))
    assert len(par)==7
    lo=[];hi=[]
    for i,t in D:
        if edge(i,i+t) in E:l=h=8
        elif t==6:l=h=7
        else:
            l=6 if t==5 and all((i+j)%N in par for j in range(5)) else t
            h=8
            for a in V:
                d=(i-a)%N
                if d+t<=5:h=min(h,(8 if edge(a,a+5) in E else 7)-(5-t))
                if d+t<=6 and edge(a,a+6) not in E:h=min(h,7-(6-t))
        assert l<=h;lo.append(l);hi.append(h)
    basic=[]
    for i,t in D:
        if t==1:continue
        v=I[i,t]
        for u in (I[i,t-1],I[(i+1)%N,t-1]):
            if lo[u]!=8 or lo[v]!=8:basic.append((u,v,1))
    caps=[range(1,hi[I[i,1]]+1) if i in par else (0,) for i in V]
    total=0;result=[]
    for w in product(*caps):
        total+=1;l=lo.copy();h=hi.copy();links=basic.copy()
        for i in par:l[I[i,1]]=h[I[i,1]]=w[i]
        def vec(S):return tuple(sum(w[i]>=j for i in S) for j in range(1,5))
        def le(a,b):return all(x<=y for x,y in zip(a,b))
        families=[[(k,vec(s)) for k,s in A],[(k,(*sorted((w[a],w[b])),*(-v for v in vec(s)))) for k,a,b,s in F],[(k,(vec(s),vec(t))) for k,s,t in G]]
        for typ,f in enumerate(families):
            def below(a,b):
                return le(a,b) if typ<2 else ((le(b[0],a[0]) and le(b[1],a[1])) or (le(b[0],a[1]) and le(b[1],a[0])))
            for (u,a),(v,b) in combinations(f,2):
                ab=below(a,b);ba=below(b,a)
                if ab:links.append((u,v,int(not ba)))
                if ba:links.append((v,u,int(not ab)))
        valid=True
        while valid:
            changed=False
            for u,v,d in links:
                if l[u]+d>h[v]:valid=False;break
                if l[v]<l[u]+d:l[v]=l[u]+d;changed=True
                if h[u]>h[v]-d:h[u]=h[v]-d;changed=True
            if not changed:break
        if not valid:continue
        fp={k:vec(s) for k,a,b,s in F}
        for i in J:
            n=(i+6)%N;one=[I[(n+j)%N,1] for j in range(6)];two=[I[(n+j)%N,2] for j in range(5)]
            if not all(l[k]==h[k]==l[one[0]] for k in one):continue
            if all(l[k]==h[k]==l[two[0]] for k in two) or (all(k in fp for k in two) and len({fp[k] for k in two})==1):valid=False;break
        if valid:result.append('word '+''.join(map(str,w))+' ranks '+''.join(str(a)+str(b) for a,b in zip(l,h)))
    return total,result

def main():
    expected={(2,5,6):(15,2688,{1:17,2:215,3:30},'c33ff14990d041d973ae27f76389901d0cbf69fb6a960076744fc0ededc7e81e'),(3,4,6):(10,1280,{1:16,2:310},'f1793cd9e2281f1acfffee3284650f958f5c2f8dd95cd8d08b5436da21762975'),(3,5,5):(6,768,{1:10,2:243},'7a6c74938d7366ebdbf5b681a22483365638378d1b7e674f17710d0b3f1ba20a'),(4,4,5):(7,1344,{1:14,2:319,3:56},'2969aabc0f3af124a00ab472267af892711d76229a767f75bf469b2ca923f05a')}
    for part,kk in keys().items():
        ng,ni,nw,digest=expected[part];out=[];total=0;degrees=Counter()
        assert len(kk)==ng
        for J,K in sorted(kk):
            before,words=rank_words(J,K);total+=before
            degrees.update(len(set(w.split()[1])-{'0'}) for w in words)
            out.append('shape '+','.join(map(str,J))+', removed '+str(sum(1<<i for i in K)));out.extend(words)
        data=('\n'.join(out)+'\n').encode();h=sha256(data).hexdigest()
        assert (len(kk),total,dict(degrees),h)==(ng,ni,nw,digest)
        name='pair'+''.join(map(str,part))+'_rank_output.txt';Path(name).write_bytes(data)
        print('PASS',part,len(kk),total,dict(sorted(degrees.items())),len(data),h,flush=True)
if __name__=='__main__':main()
