"""Exact central-reflection stress, actual crossed witnesses, all mixed edges."""
import json,itertools,math
from transport import add,sub,mul,conj,N,scale,prod,div,representative,mod_inverse_gaussian,gaussian

def run(ps,H):
    gs=list(map(gaussian,ps)); G=prod(gs); Q=N(G); m=len(ps)
    U=[set() for _ in gs]; W={}
    for i,j in itertools.permutations(range(m),2):
        gi,gj=gs[i],gs[j]; inv=mod_inverse_gaussian(gj,gi); W[i,j]=[]
        for h in H:
            t=scale(conj(mul(gi,gj)),h)
            u=representative(mul(inv,t),gi); v=div(sub(mul(gj,u),t),gi)
            U[i].add(u); U[j].add(sub(gj,v)); W[i,j].append((h,u,v))
    A=[{mul(div(G,gi),u) for u in us} for gi,us in zip(gs,U)]
    B=[{sub(G,a) for a in aa} for aa in A]; AA=set.union(*A);BB=set.union(*B)
    n=len(AA); assert n==len(BB)==sum(map(len,A)) and not AA&BB
    palette={N(sub(a,b)) for a in AA for b in BB}; assert 0 not in palette
    assert len(AA)*len(BB)==n*n
    witnesses=set(); per_pair=[]; checks=0
    for i,j in itertools.combinations(range(m),2):
        if ps[i]>ps[j]:i,j=j,i
        assert len({h%ps[i] for h in H})==len(H)
        h0,u0,v0=W[i,j][0]; a=mul(div(G,gs[i]),u0)
        good=[]
        for h,u,v in W[i,j]:
            b=mul(div(G,gs[j]),v)
            assert a in A[i] and b in B[j]
            l=N(sub(a,b)); assert l in palette
            d=sub(u0,u)
            good_residue=all(N(d)%p!=0 or any(x%p for x in mul(d,gs[t])) for t,p in [(i,ps[i]),(j,ps[j])])
            # conjugate gamma divides d iff d*gamma has both coordinates divisible by p
            good_residue=all(any(x%p for x in mul(d,gs[t])) for t,p in [(i,ps[i]),(j,ps[j])])
            actual=Q//math.gcd(Q,l)==ps[i]*ps[j]
            assert good_residue==actual
            checks+=1
            if actual:good.append((h,l))
        assert len(good)>=len(H)-50
        selected=[]
        for h,l in good:
            if not selected or h-selected[-1][0]>=10:selected.append((h,l))
        assert len({l for h,l in selected})==len(selected)
        assert not witnesses&{l for h,l in selected}
        witnesses.update(l for h,l in selected)
        per_pair.append(dict(pair=[ps[i],ps[j]],good=len(good),selected=len(selected)))
    assert len(witnesses)*40>=n
    return dict(primes=ps,H=len(H),n=n,K=len(palette),selected=len(witnesses),checks=checks,perPair=per_pair,primitiveGcd=math.gcd(*palette),subperiod=max(map(N,AA|BB))<Q**2,edges=n*n)

if __name__=='__main__':
    rows=[]
    for ps,M in [([149,157],120),([149,157,1009],120),([229,1009,1013],160)]:
        H=[h for h in range(1,2*M,2) if math.gcd(h,math.prod(ps))==1]
        row=run(ps,H); rows.append(row); print(row,flush=True)
    with open('central-stress-results.json','w') as f:json.dump(rows,f,indent=2)
