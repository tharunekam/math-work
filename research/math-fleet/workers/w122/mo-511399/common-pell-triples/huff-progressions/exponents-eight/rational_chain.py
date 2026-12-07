from chain_mod import *
import sympy as sp
X=sp.Symbol('P')
def P(f):
    return sp.Poly.from_list(list(reversed(f)),gens=X,domain=sp.ZZ)
@lru_cache(None)
def constraints(rows):
    fs=set(first(u,v) for u,v in itertools.combinations(rows,2));fs.discard(())
    return tuple(sorted(fs,key=lambda f:(len(f),f)))
def solve(rows):
    fs=constraints(rows);ps=[P(f) for f in fs]
    if not ps:return ('none',())
    g=ps[0].primitive()[1];res=abs(int(ps[0].content()))
    for p in ps[1:]:
        content,p=p.primitive();res*=abs(int(content))
        k=g.gcd(p)
        if g!=k:
            t=int(g.exquo(k).resultant(p.exquo(k)));assert t;res*=abs(t)
        g=k
        if g.degree()==0:break
    if g.degree()>0:return ('polynomial',tuple(reversed([int(z) for z in g.all_coeffs()])))
    qs=sp.factorint(res)
    for q in qs:
        if q<=3:continue
        gf=None
        for f in fs:
            p=sp.Poly.from_list(list(reversed(f)),gens=X,modulus=q)
            if p.is_zero:continue
            gf=p if gf is None else gf.gcd(p)
            if gf.degree()==0:break
        if gf is None:
            assert q<100000
            pp=sp.primerange(2,q)
        else:
            pp=[]
            for f,m in gf.factor_list()[1]:
                if f.degree()==1:pp.append(int(-f.nth(0)*pow(int(f.nth(1)),-1,int(q)))%q)
        for p in pp:
            if 1<p<q and sp.isprime(p):
                assert len(set(same(p,q,row) for row in rows))>1
    return ('cleared',tuple(sorted(int(q) for q in qs)))
if __name__=='__main__':
    for fname in sorted(glob.glob('six-*-*.txt')):
        types=collections.Counter()
        for rows in load(fname):
            if quick(rows):continue
            t,fs=solve(rows);types[t,fs]+=1
        print(fname,types,flush=True)
