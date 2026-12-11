from math import gcd
import json

def tables(m):
    Q=1<<m; q=Q-1
    for poly in range(Q+1,2*Q,2):
        a=1; exp=[]; seen=set()
        for _ in range(q):
            if a==0 or a in seen: break
            exp.append(a);seen.add(a);a<<=1
            if a&Q:a^=poly
        if len(exp)==q and a==1:
            return poly,exp,{x:i for i,x in enumerate(exp)}
    raise AssertionError(m)

def f_for(q,exp,log,g):
    inv=pow(g,-1,q)
    return [0]+[(2*inv*log[1^exp[(g*x)%q]]-x)%q for x in range(1,q)]

def check(F,graph):
    q=len(F)
    assert all(F[x]==F[-x%q] for x in range(q))
    assert len({(F[x]+x)%q for x in range(q)})==q
    assert len({(F[x]-x)%q for x in range(q)})==q
    for r in range(1,q):
        assert sorted((F[x]-F[(x-r)%q])%q for x in range(1,q) if x!=r)==[z for z in range(q) if z not in (r,q-r)]
    pairs=0
    if graph:
        masks=[]
        for s in range(q):
            for t in range(q):
                mask=sum(1<<(r*q+(F[(r-s)%q]-t)%q) for r in range(q) if r!=s)
                assert not (mask>>(s*q+t))&1 and mask.bit_count()==q-1
                masks.append(mask)
        for i,A in enumerate(masks):
            s,t=divmod(i,q)
            for j in range(i):
                r,u=divmod(j,q)
                assert ((A>>j)&1)==((masks[j]>>i)&1)
                assert (A&masks[j]).bit_count()==int(s!=r and (t-u)%q not in ((r-s)%q,(s-r)%q))
                pairs+=1
    return (q-1)*(q-2),pairs

if __name__=='__main__':
    result=[]
    for m in range(2,11):
        q=(1<<m)-1;poly,exp,log=tables(m)
        gens=[g for g in range(1,q) if gcd(g,q)==1]
        Fs={tuple(f_for(q,exp,log,g)) for g in gens}
        assert len(Fs)*m==len(gens)
        assert all(tuple((-a)%q for a in F) in Fs for F in Fs)
        assert sum(F==tuple((-a)%q for a in F) for F in Fs)==int(m==2)
        # Check every distinct function for small q, representative at larger q.
        checks=sorted(Fs) if m<=6 else [min(Fs)]
        counts=[check(F,m<=5) for F in checks]
        if q==31:
            observed=[(4,8,24,16,30,17,6,1,23,29,27,3,15,12,2),(6,12,19,24,22,7,28,17,21,13,26,14,11,25,3),(8,16,18,1,11,5,20,2,26,22,13,10,21,9,4)]
            assert {tuple(F[1:16]) for F in Fs}==set(observed)|{tuple(-x%q for x in f) for f in observed}
        result.append(dict(m=m,q=q,primitive_polynomial=poly,primitive_generators=len(gens),distinct_functions=len(Fs),tested_functions=len(checks),ordered_differences=sum(a for a,b in counts),graph_pairs=sum(b for a,b in counts)))
    print(json.dumps(result,indent=2))
