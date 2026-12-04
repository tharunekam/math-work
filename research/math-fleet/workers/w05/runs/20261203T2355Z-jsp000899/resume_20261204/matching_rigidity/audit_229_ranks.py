"""Independent mask enumeration and Python rank-word propagation on 2+2+9."""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from thirteen_multi_geometry import graph

def graph_keys():
    keys=set()
    for mask in range(1<<13):
        J={i for i in range(13) if mask>>i&1}
        if any((i+6)%13 in J for i in J):continue
        for K in combinations(J,3):
            ns=[set() for _ in range(13)]
            for i in range(13):
                for d in ([6] if (i-6)%13 not in J else [])+([5] if i in J-set(K) else []):
                    j=(i+d)%13;ns[i].add(j);ns[j].add(i)
            unused=set(range(13));sizes=[]
            while unused:
                comp=[unused.pop()]
                for i in comp:
                    for j in ns[i]&unused:
                        unused.remove(j);comp.append(j)
                sizes.append(len(comp))
            if sorted(sizes)==[2,2,9]:
                def tr(A,s,k):return tuple(sorted((s*i+k)%13 for i in A))
                keys.add(min((tr(J,s,k),tr(K,s,k)) for s in (-1,1) for k in range(13)))
    return sorted(keys)

def source_rows():
    data=Path(__file__).resolve().parents[1]/'global_forcing'/'two_two_nine_ranks.txt'
    rows={}
    for line in data.read_text().splitlines():
        a,b,c,d=line.split()
        if a=='shape':
            key=tuple(map(int,b.strip(',').split(','))),tuple(i for i in range(13) if int(d)>>i&1)
            assert key not in rows
            rows[key]={}
        else:
            assert b not in rows[key]
            rows[key][b]=d
    return rows

def propagated(jset,kset):
    edges,ns,parents,As,Fs,Gs,initial=graph(jset,kset)
    assert len(parents)==7
    chords=sorted(initial);ix={t:i for i,t in enumerate(chords)}
    basic=[(ix[u],ix[i,k],1)
           for i,k in chords if k>1 for u in ((i,k-1),((i+1)%13,k-1))
           if initial[u][0]!=8 or initial[i,k][0]!=8]
    caps=[range(1,initial[i,1][1]+1) if i in parents else [0] for i in range(13)]
    lo0=[initial[t][0] for t in chords];hi0=[initial[t][1] for t in chords]
    def le(a,b):return all(x<=y for x,y in zip(a,b))
    out={};total=0
    for w in product(*caps):
        total+=1
        def vec(items):return tuple(sum(w[i]>=j for i in items) for j in range(1,5))
        lo=lo0[:];hi=hi0[:];links=basic[:]
        for i in parents:lo[ix[i,1]]=hi[ix[i,1]]=w[i]
        families=([ (ix[t],vec(s)) for t,s in As],
                  [ (ix[t],(*sorted((w[a],w[b])),*tuple(-q for q in vec(m)))) for t,a,b,m in Fs],
                  [ (ix[t],(vec(s),vec(u))) for t,s,u in Gs])
        for k,vals in enumerate(families):
            def below(a,b):
                if k<2:return le(a,b)
                return (le(b[0],a[0]) and le(b[1],a[1])) or (le(b[0],a[1]) and le(b[1],a[0]))
            for (i,a),(j,b) in combinations(vals,2):
                ab,ba=below(a,b),below(b,a)
                if ab:links.append((i,j,int(not ba)))
                if ba:links.append((j,i,int(not ab)))
        valid=True
        while valid:
            changed=False
            for i,j,d in links:
                if lo[i]+d>hi[j]:valid=False;break
                if lo[j]<lo[i]+d:lo[j]=lo[i]+d;changed=True
                if hi[i]>hi[j]-d:hi[i]=hi[j]-d;changed=True
            if not changed:break
        if not valid:continue
        fp={t:vec(m) for t,a,b,m in Fs}
        for i in jset:
            n=(i+6)%13
            vals={(lo[ix[(n+k)%13,1]],hi[ix[(n+k)%13,1]]) for k in range(6)}
            if len(vals)!=1 or any(a!=b for a,b in vals):continue
            sides=[((n+k)%13,2) for k in range(5)]
            V={(lo[ix[u]],hi[ix[u]]) for u in sides}
            if len(V)==1 and all(a==b for a,b in V):valid=False;break
            if all(u in fp for u in sides) and len({fp[u] for u in sides})==1:valid=False;break
        if valid:
            word=''.join(map(str,w))
            out[word]=''.join(str(a)+str(b) for a,b in zip(lo,hi))
    return out,total
def run():
    target=source_rows();keys=graph_keys()
    assert set(keys)==set(target)
    words=before=0
    for key in keys:
        found,considered=propagated(*key)
        assert found==target[key]
        print(key,'initial',considered,'accepted',len(found),flush=True)
        words+=len(found);before+=considered
    print('verified shapes',len(keys),'original words',before,'all rank-consistent words',words)
if __name__=='__main__':run()
