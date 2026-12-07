"""Verify the index-conditioned Vega portfolios through the infinite projective endpoint.

Run from the strengthened-degree directory or pass the JSON packet as an argument.
The authenticated parent verifier provides the signed corner construction and
the published projective interpolation, fractions, and finite tail partitions.
"""
from fractions import Fraction
from pathlib import Path
import hashlib,sys,json
import numpy as np
here=Path(__file__).resolve().parent
for p in (here, here.parent):
    if (p/'independent_projective_degree.py').is_file():sys.path.insert(0,str(p));break
from independent_projective_degree import blocks,coeff,fractions,Q,S,TAIL
def segmented_case(mu,nu,raw):
    table={(j["left"],j["right"]):j["mixture"] for j in raw}
    assert len(table)==len(raw)
    aggregate=[]
    active_key=None
    checks=0;worst=Fraction(0);rows=[]
    def check_interval(G,dG,P,Z,L,R):
        nonlocal checks,worst
        plans=table.pop(active_key)
        N=sum(m for m,_ in plans)
        assert 0<N<=(1<<20)
        groups=sorted(G)
        cap={h:np.zeros_like(Z[0]) for h in P}
        assert Q*Q*N + (Q*Q//S)*N < 2**63
        for count,order in plans:
            assert count>0 and sorted(order)==groups
            left=fractions(G,dG,order,L)
            right=left if R==L else fractions(G,dG,order,R)
            top={g:np.maximum(left[g],right[g]) for g in groups}
            for a,b in P:cap[a,b]+=count*np.outer(top[a],top[b])
        divisor=(Q*Q//S)*N
        hi={key:(v+divisor-1)//divisor for key,v in cap.items()}
        upper=[np.zeros_like(Z[0]) for _ in range(3)]
        for key in hi:
            for j in range(3):upper[j]+=hi[key]*P[key][j]
        # Establish integer safety independently, before multiplying by endpoint coordinates.
        abs_bound=max(1,2*max(1,L,0 if R is None else R)**2)
        assert 3*abs_bound*25*max(int(abs(x).max()) for x in upper)<2**63
        assert 3*abs_bound*S*max(int(abs(x).max()) for x in Z)<2**63
        assert min(int(v.min()) for v in hi.values())>=0 and max(int(v.max()) for v in hi.values())<=S
        h0=(1,L);h1=(0,1) if R is None else (1,R)
        points=[(h0,h0)] if L==R else [(h0,h0),(h0,h1),(h1,h1)]
        margin=Fraction(1)
        for (u,v),(r,s) in points:
            def polar(T): return (u*r)*T[0]+(u*s+r*v)*T[1]+(v*s)*T[2]
            n,d=polar(upper),polar(Z)
            assert np.all(d>=0) and np.all(25*n<=d*S)
            assert np.all(25*n[d>0]<d[d>0]*S)
            # Use integers to find the exact maximum without float division.
            loc=Fraction(0)
            for a,b in zip(n.flat,d.flat):
                ai,bi=int(a),int(b)
                if bi and ai*loc.denominator>loc.numerator*bi:loc=Fraction(ai,bi)
            upper_ratio=loc/(2*S)
            margin=min(margin,Fraction(1,50)-upper_ratio)
            worst=max(worst,upper_ratio)
            checks+=d.shape[0]*(d.shape[0]+1)//2
        aggregate.append(dict(left=active_key[0],right=active_key[1],orders=len(plans),upper=str(Fraction(1,50)-margin)))
        return str(margin)
    for i in range(4,20):
        active_key=(i,i)
        _,G,P,Z=blocks(i,mu,nu,False)
        zero=np.zeros_like(Z)
        check_interval(G,{g:np.zeros_like(v) for g,v in G.items()},
                       {h:(p,zero,zero) for h,p in P.items()},(Z,zero,zero),0,0)
    samples=[blocks(i,mu,nu,True) for i in (20,21,23,29)]
    assert all(x[0]==samples[0][0] for x in samples)
    G=samples[0][1]; dG={g:samples[1][1][g]-v for g,v in G.items()}
    for n,x in zip((0,1,3,9),samples):
        for g in G:
            assert np.all(dG[g]>=0) and np.array_equal(G[g]+n*dG[g],x[1][g])
            assert np.all((G[g]>0)|(dG[g]==0))
    P={h:coeff(*(x[2][h] for x in samples[:3])) for h in samples[0][2]}
    Z=coeff(*(x[3] for x in samples[:3]))
    n=9
    for h,(p,q,r) in P.items():assert np.array_equal(p+2*n*q+n*n*r,12*samples[3][2][h])
    assert np.array_equal(Z[0]+2*n*Z[1]+n*n*Z[2],12*samples[3][3])
    starts=tuple(sorted(k[0] for k in table if k[0]>=20))
    assert starts and starts[0]==20 and all(isinstance(x,int) and x>=20 for x in starts)
    assert all(any(a<=x and (b is None or x<=b) for a,b in zip(starts,(*starts[1:],None))) for x in TAIL[mu,nu])
    for l,r in zip(starts,(*starts[1:],None)):
        active_key=(l,r)
        rows.append((l,r,check_interval(G,dG,P,Z,l-20,None if r is None else r-20)))
    assert not table
    return {"variant":[mu,nu],"segments":aggregate,"tracked_rays":len(samples[0][0]),"projective_intervals":rows,
            "symmetric_scalar_checks":checks,"upper":str(worst),"strict_margin":str(Fraction(1,50)-worst)}


if __name__=='__main__':
    packet=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else (here/'segmented-priorities.json').read_bytes()
    entries=json.loads(packet)['cases']; assert sorted((c['mu'],c['nu']) for c in entries)==[(0,0),(0,1),(1,0),(1,1)]
    out=[segmented_case(c['mu'],c['nu'],c['intervals']) for c in entries]
    print(json.dumps(dict(input_sha256=hashlib.sha256(packet).hexdigest(),variants=out,
        total_symmetric_controls=sum(z['symmetric_scalar_checks'] for z in out),
        all_index_upper=str(max(Fraction(z['upper']) for z in out))),sort_keys=True,indent=2))

