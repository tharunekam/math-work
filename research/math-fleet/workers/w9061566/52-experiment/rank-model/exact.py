"""Verify an integer dual certificate for the finite ordered-representation cap.

The checker uses integer arithmetic. LP solvers and trigonometric evaluations
are needed only to discover a certificate. Every spectral input is checked by
one integer inequality on each unordered pair in [0,328].
"""
import gzip
import json
from collections import defaultdict
from pathlib import Path

from rank_rows import branch_data, make_row

N = 328
SCALE = 1 << 20

def read_json(path):
    with (gzip.open(path, 'rt') if str(path).endswith('.gz') else open(path)) as f:
        return json.load(f)

def allowed(s, r):
    return (0 <= r <= min(7, s+1, 657-s) and (s > N or r > 0) and
            (s % 2 == 0 or r % 2 == 0) and (s != 0 or r == 1) and
            (s != 1 or r == 2) and (s != 2 or r % 2 == 1))

class IntegerModel:
    def __init__(self,k,known,excluded,five,tables,lift=False):
        self.k=k
        self.fixed=set(known)
        self.bounds=[(int(i in self.fixed),int(i not in excluded)) for i in range(N+1)]
        self.sites=[]
        for s in range(2*N+1):
            site=[]
            for r in range(8):
                if allowed(s,r):
                    site.append((len(self.bounds),r))
                    self.bounds.append((0,1))
            self.sites.append(site)
        self.d=[None]+list(range(len(self.bounds),len(self.bounds)+N))
        self.bounds.extend((0,min(k,N+1-h)) for h in range(1,N+1))
        self.e=[None]+list(range(len(self.bounds),len(self.bounds)+N))
        self.bounds.extend((0,min(k,N+1-h)**2) for h in range(1,N+1))
        self.edges={}
        if lift:
            for a in range(N+1):
                for b in range(a+1,N+1):
                    self.edges[a,b]=len(self.bounds)
                    self.bounds.append((0,1))
        self.atoms=list(range(len(self.bounds),len(self.bounds)+len(branch_data())))
        self.bounds.extend([(0,1)]*len(self.atoms))
        self.five=five
        self.tables=tables
        self.checked={}
        self.objective=[0]*len(self.bounds)
        for site in self.sites:
            for j,r in site:
                self.objective[j]=-r*r
        for j in self.e[1:]: self.objective[j]=2

    def sumterms(self,fn):
        return [(j,r*fn(s)) for s,site in enumerate(self.sites) for j,r in site]

    def offsets(self,axis,i):
        if axis=='sum':
            return [(a,i-a,1 if 2*a==i else 2) for a in range(max(0,i-N),i//2+1)]
        assert axis=='diff' and 1<=i<=N
        return [(a,a+i,1) for a in range(N+1-i)]

    def spectral(self,key):
        if key in self.checked: return self.checked[key]
        A,C,V=self.tables[key]
        assert (len(A),len(C),len(V))==(N+1,2*N+1,N+1)
        assert all(type(i) is int for row in (A,C,V) for i in row)
        delta=max(0,max(2*A[a]*A[b]-C[a+b]-V[a-b] for a in range(N+1) for b in range(a+1)))
        self.checked[key]=(A,C,V,delta)
        return self.checked[key]

    def row(self,tag):
        """Return integer coefficients, RHS and numerical row normalization."""
        typ,*args=tag
        k=self.k
        if typ.startswith("prefix_") or typ=="rank_window":
            return make_row(tag,k,self.atoms)
        if typ in ('one','parity','fixedsum'):
            assert len(args)==1 and type(args[0]) is int and 0<=args[0]<=2*N
        if typ in ('quad','fixeddiff'):
            assert type(args[0]) is int and 1<=args[0]<=N
        if typ=='quad':
            assert len(args)==2 and type(args[1]) is int
        if typ=='card': return [(a,1) for a in range(N+1)],k,1
        if typ in ('forcededge','edge_upper','edge_lower'):
            a,b=args[:2]
            assert 0<=a<b<=N
            j=self.edges[a,b]
            if typ=='forcededge':
                assert a in self.fixed
                return [(j,1),(b,-1)],0,1
            if typ=='edge_upper':
                side=args[2]
                assert side in (a,b)
                return [(j,1),(side,-1)],0,1
            return [(a,1),(b,1),(j,-1)],1,1
        if typ=='edge_sum':
            s,=args
            assert 0<=s<=2*N
            loc=self.sites[s]+([(s//2,-1)] if s%2==0 else [])
            return loc+[(self.edges[a,b],-2) for a,b,_ in self.offsets('sum',s) if a<b],0,1
        if typ=='edge_diff':
            h,=args
            assert 1<=h<=N
            return [(self.d[h],1)]+[(self.edges[a,b],-1) for a,b,_ in self.offsets('diff',h)],0,1
        if typ=='edge_degree':
            i,=args
            assert 0<=i<=N
            return [(i,1-k)]+[(self.edges[min(i,j),max(i,j)],1) for j in range(N+1) if j!=i],0,1
        if typ=='one':
            s,=args
            return [(j,1) for j,r in self.sites[s]],1,1
        if typ=='parity':
            s,=args
            assert s%2==0
            return [(j,1) for j,r in self.sites[s] if r%2]+[(s//2,-1)],0,1
        if typ=='mass': return self.sumterms(lambda s:1),k*k,1
        if typ=='dmass': return [(h,1) for h in self.d[1:]],k*(k-1)//2,1
        if typ=='odd':
            return self.sumterms(lambda s:s%2)+[(self.d[h],-2) for h in range(1,N+1,2)],0,1
        if typ=='m1':
            return self.sumterms(lambda s:s)+[(a,-2*k*a) for a in range(N+1)],0,N
        if typ=='m2':
            return (self.sumterms(lambda s:s*s)+[(self.d[h],2*h*h) for h in range(1,N+1)]
                    +[(a,-4*k*a*a) for a in range(N+1)],0,N*N)
        if typ=='m4cut':
            u,c=args
            assert type(u) is int and type(c) is int
            terms=self.sumterms(lambda s:-(s-2*u)**4)
            terms.extend((self.d[h],-2*h**4) for h in range(1,N+1))
            terms.extend((a,4*k*(a-u)**4+24*c*(a-u)**2) for a in range(N+1))
            return terms,12*c*c,N**4
        if typ=='quad':
            h,j=args
            return [(self.d[h],2*j+1),(self.e[h],-1)],j*(j+1),1
        if typ in ('fixedsum','fixeddiff'):
            i,=args
            axis='sum' if typ=='fixedsum' else 'diff'
            terms=[]
            known=0
            for a,b,m in self.offsets(axis,i):
                if a in self.fixed and b in self.fixed: known+=m
                elif a in self.fixed: terms.append((b,m))
                elif b in self.fixed: terms.append((a,m))
            other=self.sites[i] if axis=='sum' else [(self.d[i],1)]
            return terms+[(j,-v) for j,v in other],-known,1
        if typ=='pair':
            axis,i,side,bits=args
            assert type(i) is int and side in ('lower','upper')
            assert (axis=='sum' and 0<=i<=2*N) or (axis=='diff' and 1<=i<=N)
            mask=int(bits,16)
            assert mask>=0
            terms=[]
            rhs=0
            for n,(a,b,m) in enumerate(self.offsets(axis,i)):
                choose=bool((mask>>n)&1)
                if a==b:
                    terms.append((a,m if side=='lower' else -m))
                elif side=='lower':
                    if choose:
                        terms.extend([(a,m),(b,m)])
                        rhs+=m
                else: terms.append((a if choose else b,-m))
            loc=self.sites[i] if axis=='sum' else [(self.d[i],1)]
            terms.extend((v,-w if side=='lower' else w) for v,w in loc)
            return terms,rhs,1
        if typ=='five':
            center,=args
            assert len(center)==5 and all(type(c) is int for c in center)
            f=self.five
            K=f['K']
            terms=self.sumterms(lambda s:f['L'][s])
            terms.extend((self.d[h],-2*f['W'][h]) for h in range(1,N+1))
            terms.extend((a,2*sum(z*c for z,c in zip(fs,center))) for a,fs in enumerate(f['F']))
            rhs=f['W'][0]*k-(f['t']-f['delta'])*k*k+sum(c*c for c in center)
            return terms,rhs,K
        if typ=='spectrum':
            key,y=args
            assert type(y) is int
            A,C,V,delta=self.spectral(key)
            terms=self.sumterms(lambda s:-C[s])
            terms.extend((self.d[h],-2*V[h]) for h in range(1,N+1))
            terms.extend((a,4*y*z) for a,z in enumerate(A))
            return terms,V[0]*k+2*y*y+delta*k*k,SCALE*SCALE
        raise ValueError(typ)

EQUALITIES={'prefix_one','card','one','parity','mass','dmass','odd','m1','m2',
            'forcededge','edge_sum','edge_diff','edge_degree'}

def verify(bundle):
    if not __debug__:
        raise RuntimeError('Run this checker with ordinary Python assertion checking enabled.')
    k=bundle['k']
    assert 1<=k<=N+1 and bundle['known']==[0,1] and not bundle['excluded']
    five=bundle['five']
    assert len(five['W'])==N+1 and len(five['L'])==2*N+1
    assert len(five['F'])==N+1 and all(len(v)==5 for v in five['F'])
    assert all(type(i) is int for row in (five['W'],five['L'],*five['F']) for i in row)
    assert all(type(five[key]) is int for key in ('K','t','delta'))
    assert five['K']>0
    for a,fa in enumerate(five['F']):
        for b in range(a+1):
            assert sum(x*y for x,y in zip(fa,five['F'][b])) <= five['W'][a-b]-five['t']-five['L'][a+b]+five['delta']
    m=IntegerModel(k,bundle['known'],bundle['excluded'],five,bundle['tables'],bundle.get('lift',False))
    q=bundle['denominator']
    assert type(q) is int and q>0
    residual=[c*q for c in m.objective]
    lower=0
    used=defaultdict(int)
    for tag,mult in bundle['dual']:
        assert type(mult) is int
        if tag[0] not in EQUALITIES: assert mult<=0
        terms,rhs,_=m.row(tag)
        lower+=mult*rhs
        for j,c in terms: residual[j]-=mult*c
        used[tag[0]]+=1
    for c,(lo,hi) in zip(residual,m.bounds):
        lower+=c*(lo if c>=0 else hi)
    margin=lower+k*k*q
    assert margin>0,(margin,q)
    return {'k':k,'contradiction_numerator':margin,'denominator':q,
            'strict_margin_floor':margin//q,'spectral_tables':len(m.checked),
            'gram_pairs_per_table':(N+1)*(N+2)//2,'rows':dict(sorted(used.items()))}

if __name__=='__main__':
    import sys
    print(json.dumps(verify(read_json(sys.argv[1])),sort_keys=True))
