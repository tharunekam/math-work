"""Bernstein subdivision certificates of one positive Descartes variation."""
from math import factorial,comb
from pathlib import Path
import hashlib,json,sys
from check_finite_ranks import values,lin


def taylor(k,M):
    """Coefficient rows of N! times the endpoint Möbius polynomial at m=M+x."""
    N=k*(k+1)//2; width=k*(k-1)//2+1
    rows=[[0]*width for _ in range(N+1)]
    dif=[list(values(k,m)) for m in range(M,M+N+1)]
    fall=[1]
    for i in range(N+1):
        w=[factorial(N)//factorial(i)*c for c in dif[0]]
        for h,v in enumerate(fall):
            if v:
                rows[h]=[c+v*b for c,b in zip(rows[h],w)]
        if i<N:
            dif=[[y-x for x,y in zip(a,b)] for a,b in zip(dif,dif[1:])]
            fall=lin(fall,-i,1)
    return rows


def bern(q,h):
    N=len(q)-1; width=len(q[0]);p=[]
    for i in range(N+1):
        row=[0]*width
        for j in range(i+1):
            c=comb(i,j)*factorial(j)*factorial(N-j)*h**j
            row=[v+c*b for v,b in zip(row,q[j])]
        p.append(row)
    return p


def split(t):
    """Scaled de Casteljau midpoint children, sharing one positive scale."""
    N=len(t)-1;left=[];right=[]
    for j in range(N+1):
        left.append([x<<(N-j) for x in t[0]])
        right.append([x<<(N-j) for x in t[-1]])
        t=[[a+b for a,b in zip(x,y)] for x,y in zip(t,t[1:])]
    return left,list(reversed(right))


def test(b):
    cols=list(zip(*b))
    signs=['+' if min(v)>0 else '-' if max(v)<0 else '?' for v in cols]
    if signs[0]!='+' or signs[-1]!='-': return False
    seq=''.join(signs)
    return (seq==('+'*seq.count('+')+'?'*seq.count('?')+'-'*seq.count('-'))
        and seq.count('?')<=1)


def run(k):
    lo=k+1
    for M in [2*k+1,3*k+1,5*k+1,k*k+1]:
        tail=taylor(k,M)
        if (min(v[0] for v in tail)>=0 and tail[0][0]>0
                and all(max(v[1:])<=0 for v in tail) and max(tail[0][1:])<0):
            break
    else:raise ValueError(('tail',k))
    bits=[]
    def verify(b,path):
        if test(b):
            bits.append(path)
            return
        assert len(path)<32,(k,path)
        l,r=split(b)
        verify(l,path+'0');verify(r,path+'1')
    verify(bern(taylor(k,lo),M-lo),'')
    return {'rank':k,'tail_begins':M,'degree_in_m_bound':k*(k+1)//2,
            'mobius_degree':k*(k-1)//2,'dyadic_leaves':bits,
            'tail_taylor_sha256':hashlib.sha256(json.dumps(tail,separators=(',',':')).encode()).hexdigest()}


if __name__=='__main__':
    f=Path(__file__).with_name('REAL_RANK_RECEIPT.json')
    out=json.loads(f.read_text()) if f.exists() else {}
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        row=run(k)
        out[str(k)]=row
        f.write_text(json.dumps(out,indent=2)+'\n')
        print(k,row['tail_begins'],len(row['dyadic_leaves']),max(map(len,row['dyadic_leaves'])),flush=True)
        values.cache_clear()
