"""Check signed upper-tail population inequalities on arbitrary translated cusp charts."""
import json
import sys
from itertools import combinations
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

spec=spec_from_file_location('cusps',Path(__file__).with_name('verify-cusp-expansion.py'))
c=module_from_spec(spec); spec.loader.exec_module(c)
I=c.I
def modmat(g,n): return tuple(e%n for e in g)
def canon(g,n): return min(modmat(g,n),modmat(c.neg(g),n))
def product(a,b,n): return modmat(c.mul(a,b),n)


def short_ball(n,L):
    dist={canon(I,n):0}
    front=set(dist)
    marks=[c.S,(1,1,0,1),(1,-1,0,1)]
    for j in range(1,L+1):
        nxt={canon(c.mul(g,m),n) for g in front for m in marks}
        front=nxt-dist.keys()
        dist.update(dict.fromkeys(front,j))
    return dist


def base_candidates(n,deepest):
    out=[I]+[(u,0,0,pow(u,-1,n)) for u in range(2,n) if u*u%n in (1,n-1)]
    out+=sorted(deepest)
    unique={}
    for g in out:
        k=min((g[0],g[2]),(-g[0]%n,-g[2]%n))
        unique.setdefault(k,g)
    return list(unique.values())[:14]


def make_chart(n,g,width,leaf):
    infinity=('infty',0)
    dirs=[infinity,('integer',0)]+[('integer',s*k) for k in range(1,width+1) for s in (1,-1)]
    if leaf: dirs+=[('reciprocal',s*k) for k in range(3,width+1) for s in (1,-1)]
    maps={i:product(c.representative(i),g,n) for i in dirs}
    return dirs,{i:modmat(c.inv(v),n) for i,v in maps.items()}


def candidate(n,j,X,deeper,r,section,short,g,width,leaves,chart):
    infinity=('infty',0); zero=('integer',0)
    dirs,inverse=chart
    counts=dict.fromkeys(dirs,0); singles=dict.fromkeys(dirs,0); high=dict.fromkeys(dirs,0)
    phases={i:set() for i in dirs}
    for z in X:
        for i in dirs:
            a,b,u,v=product(inverse[i],z,n)
            w=section.get((u,v))
            if w is None:continue
            k=(w[0]*b-w[1]*a)%n
            phases[i].add(k); counts[i]+=1
            opposite=modmat(c.neg(z),n)
            if opposite not in X: singles[i]+=1
            elif z in deeper and opposite in deeper: high[i]+=1
            break
    target={i:set(ks) for i,ks in phases.items()}
    target[zero].update(phases[infinity])
    for s in (1,-1):
        for k in range(1,width+2):
            target.setdefault(('integer',s*k),set()).update(phases[('integer',s*(k-1))])
            if 2<=k<=width:
                leaf=('reciprocal',s*k)
                target.setdefault(leaf,set()).update(phases[('integer',s*k)])
                if leaf in phases:
                    target[('left',s*k)]=phases[leaf];target[('right',s*k)]=phases[leaf]
    centers=[]
    for label,ks in target.items():
        if ks:
            h=product(c.representative(label),g,n)
            centers.append([product(h,(1,k,0,1),n) for k in ks])
    for A,B in combinations(centers,2):
        for u in A:
            iu=c.inv(u)
            for v in B:
                if short.get(canon(c.mul(iu,v),n),9999)<=2*r+2:return None
    def right(i):
        mass=counts.get(i,0); split=singles.get(i,0); deep=high.get(i,0)
        return max((3*mass+1)//2,(7*(mass-split)-2*deep+3)//4+split)
    lower=right(infinity)+max(right(zero),counts[infinity]+singles[infinity])
    for s in (1,-1):
        prev=counts[zero]
        for k in range(1,width+1):
            ii=('integer',s*k); lower+=max(right(ii),prev)
            if k>=2:
                leaf=('reciprocal',s*k)
                lower+=max(right(leaf),counts[ii]+singles[ii])+2*counts.get(leaf,0)
            prev=counts[ii]
        lower+=prev
    mass=sum(counts.values());single=sum(singles.values());deep=sum(high.values())
    assert 14788*lower+8019*single+7394*deep>=29975*mass
    return dict(lower=lower,covered=mass,split=single,pairedDeep=deep,g=list(g),
                r=r,width=width,leaves=leaves)


def main():
    for line in open(sys.argv[1]):
        data=json.loads(line);n,rank=data['n'],data['rank'];D=len(rank)-1
        layers={j:set() for j in range(data['j'],D+1)}
        for j,*x in data['selected']: layers[j].add(tuple(x))
        assert all(len(v)==rank[j] for j,v in layers.items())
        candidates=base_candidates(n,layers[D])
        caps=[]
        for r in range(3):
            if c.admissible(n,r): caps.append((r,c.sections(n,r)))
        short=short_ball(n,2*caps[-1][0]+2) if caps else {}
        charts=[(g,w,l,make_chart(n,g,w,l)) for g in candidates
                for w,l in [(1,False),(2,False),(3,True)]]
        deeper=set()
        for j in range(D,data['j']-1,-1):
            X=deeper|layers[j]
            if j>=6 and len(X)<=160:
                best=dict(lower=0,covered=0);origin=0
                for g,w,l,ch in charts:
                    for r,sec in caps:
                        hit=candidate(n,j,X,deeper,r,sec,short,g,w,l,ch)
                        if hit:
                            if g==I: origin=max(origin,hit['lower'])
                            if (hit['lower'],hit['covered'])>(best['lower'],best['covered']):best=hit
                assert best['lower']<=len(X)+rank[j-1]
                if best['covered']==len(X):assert rank[j-1]>=rank[j]
                print(json.dumps(dict(n=n,j=j,D=D,mass=len(X),sphere=rank[j],deeper=len(deeper),
                                      previous=rank[j-1],origin=origin,
                                      certificate=best['lower']>=len(X)+rank[j],**best),separators=(',',':')),flush=True)
            deeper=X

if __name__=='__main__': main()
