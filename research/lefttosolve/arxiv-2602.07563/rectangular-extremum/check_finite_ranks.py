"""Descartes certificates for every integer surplus, using forward differences."""
from functools import lru_cache
from math import comb, factorial, prod
from pathlib import Path
import hashlib, json, sys


def lin(p, a, b):
    if not p:
        return []
    return [a*v+b*w for v,w in zip(p+[0],[0]+p)]


def add(*vectors):
    out=[0]*max(map(len,vectors), default=0)
    for v in vectors:
        for i,x in enumerate(v):
            out[i]+=x
    return out


def trimmed(v):
    while len(v)>1 and not v[-1]:
        v.pop()
    return v


def original(k,m):
    """H*P(m,k,(m-1)y), using raw row-major triangular denominator clearing."""
    prev={0:[1]}
    for i in range(1,k+1):
        cur={}
        for j in range(i+1):
            if j==i:
                q=add(lin(prev[j-1],i,0),lin(cur[j-1],0,m-1))
                c,e=i,0
            else:
                q=add(lin(prev.get(j,[]),i,0),
                      lin(prev.get(j-1,[]),i*(m-j),0),
                      lin(cur.get(j-1,[]),0,(i-j+1)*(m-j)*(m-1)))
                c,e=i*(m-j),-(i-j)*(m-1)
            if j:
                del prev[j-1]
            for tab in (prev,cur):
                for t in tab:
                    tab[t]=trimmed(lin(tab[t],c,e))
            cur[j]=trimmed(q)
        prev=cur
    p=prev[k]
    assert p[0]==factorial(k)*prod((m-a)*(k-b) for a in range(k) for b in range(k-a))
    return p


@lru_cache(maxsize=None)
def values(k,m):
    k1=k-1
    L=k1*(k1-1)
    a,b=k*(k1-1),k1*k1
    p=original(k,m)
    d=k*k1//2
    assert len(p)==d+1
    v=[p[-1]]
    step=[1]
    for c in reversed(p[:-1]):
        v=lin(v,a,b)
        step=lin(step,L,L)
        v=[x+c*y for x,y in zip(v,step)]
    return tuple(v)


def variation(cols):
    signs=[x>0 for x in cols if x]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def tail(k,M):
    N=k*(k+1)//2
    a=[list(values(k,m)) for m in range(M,M+N+1)]
    differences=[]
    for _ in range(N+1):
        differences.append(a[0])
        a=[[y-x for x,y in zip(a[i],a[i+1])] for i in range(len(a)-1)]
    leading=differences[0]
    if not (leading[0]>0 and max(leading[1:])<0):
        return None
    if any(x[0]<0 or max(x[1:])>0 for x in differences):
        return None
    digest=hashlib.sha256(json.dumps(differences,separators=(',',':')).encode()).hexdigest()
    return {'tail_begins':M,'dimension_degree_bound':N,'forward_difference_sha256':digest,
            'positive_first_column_entries':sum(x[0]>0 for x in differences),
            'negative_other_entries':sum(v<0 for x in differences for v in x[1:]),
            'zero_entries':sum(v==0 for x in differences for v in x)}


def run(first,last):
    path=Path(__file__).with_name('FINITE_RANK_RECEIPT.json')
    result=json.loads(path.read_text()) if path.exists() else {}
    for k in range(first,last+1):
        for M in [2*k+1,3*k+1,5*k+1,k*k+1]:
            cert=tail(k,M)
            if cert:
                break
        assert cert, k
        small=[]
        for m in range(k+1,M):
            c=values(k,m)
            assert c[0]>0>c[-1] and variation(c)==1,(k,m)
            small.append(next(i for i,p in enumerate(c) if p<0))
        cert['finite_first_negative_indices']=small
        cert['mobius_degree']=k*(k-1)//2
        result[str(k)]=cert
        path.write_text(json.dumps(result,indent=2)+'\n')
        print(k,cert['tail_begins'],cert['dimension_degree_bound'],len(small),flush=True)
        values.cache_clear()

if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]))
