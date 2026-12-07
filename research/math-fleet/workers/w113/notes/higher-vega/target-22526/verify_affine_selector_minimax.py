"""Enumerate every pointwise-compatible sharp endpoint table and check an exact separating inequality."""
import json
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from itertools import islice
import numpy as np
from verify_deficient_cover import read,PINS
from verify_strict_joins import adjacent
D=Path(__file__).resolve().parent
def audit(packet=None, max_patterns=None):
    if packet is None:
        packet=json.loads((D/'u2-all-common-tables-dual.json').read_bytes())
    flag=packet['flag']
    src=read(f'sharp-joins-{flag}.json',PINS[flag]);sharp=packet.get('sharp_generators',src['sharp']);assert sorted(set(sharp))==list(sharp) and set(sharp)<=set(src['sharp']);V=np.array(src['extremeRays'],np.int64);S=V.sum(axis=1);sites=src['sites']
    A=np.array([[int(adjacent(i,j))for i in sites]for j in sites]);masks=np.arange(1<<len(sites));nbits=(masks[:,None]>>np.arange(len(sites)))&1
    def endpoints(i):
        v=V[i];z=2*nbits*v;rem=S[i]-z.sum(axis=1);points=[]
        for j in range(len(v)):
            keep=(nbits[:,j]==0)&(rem>=0)&(rem<=2*v[j]);q=z[keep].copy();q[:,j]+=rem[keep];points.append(q)
        y=np.unique(np.vstack(points),axis=0);assert np.all(y.sum(axis=1)==S[i]) and np.all((y>=0)&(y<=2*v))
        return y
    choices=[];self_inverse=[];pair_inverse=[];pair_sites=[]
    for i in sharp:
        y=endpoints(i);c=25*((y@A)*y).sum(axis=1);assert np.min(c)==4*S[i]**2
        choices.append(y[c==4*S[i]**2])
        hi=c[c>4*S[i]**2]
        if len(hi):self_inverse.append(F(4*int(S[i])**2,int(hi.min())-4*int(S[i])**2))
    d=len(sharp);conn={}
    for a in range(d):
      for b in range(d):
        if a==b:continue
        cost=25*(choices[a]@A)@choices[b].T;target=4*S[sharp[a]]*S[sharp[b]];assert cost.min()<=target
        ok=cost<=target if cost.min()==target else np.ones_like(cost,dtype=bool)
        if a<b and cost.min()==target and np.any(cost>target):
            pair_inverse.append(F(int(target),int(cost[cost>target].min())-int(target)));pair_sites.append((a,b))
        conn[a,b]=[sum(1<<int(i)for i in np.flatnonzero(v))for v in ok]
    def visit(dom,chosen):
        if not dom:yield [chosen[a]for a in range(d)];return
        l=min(dom,key=lambda x:(dom[x].bit_count(),x));mask=dom.pop(l)
        while mask:
            b=mask&-mask;x=b.bit_length()-1;mask^=b;sub={j:c&conn[l,j][x]for j,c in dom.items()}
            if all(sub.values()):yield from visit(sub,{**chosen,l:x})
    stream=visit({i:(1<<len(v))-1 for i,v in enumerate(choices)},{})
    patterns=list(stream if max_patterns is None else islice(stream,max_patterns+1))
    if max_patterns is not None and len(patterns)>max_patterns:
        raise AssertionError('enumeration exceeds discovery limit')
    ay=np.array([np.array([choices[a][q]@A for a,q in enumerate(p)])for p in patterns]);W=sum(r['weight']for r in packet['rows'])
    scores=[F(0)for _ in patterns];n=0
    direct=0;tested=set()
    for row in packet['rows']:
        if 'anchor'in row:
            a,b=row['anchor'];w=row['weight'];assert 0<=a<d and 0<=b<d and a!=b and type(w)is int and w>0
            for k,pat in enumerate(patterns):
                val=int(ay[k,a]@choices[b][pat[b]])
                scores[k]+=F(w*25*val,W*4*int(S[sharp[a]])*int(S[sharp[b]]))
            direct+=1;continue
        i=row['i'];assert i not in sharp and 0<=i<len(V);y=endpoints(i);e=((y@A)*y).sum(axis=1);s=int(S[i]);mu=row['mix']
        assert type(row['weight'])is int and row['weight']>0 and all(type(x)is int and x>=0 for x in mu)and len(mu)==d+1 and sum(mu)>0
        den=lcm(s,*map(int,S[sharp]));fac=np.array([mi*(den//int(S[j]))for mi,j in zip(mu,sharp)],np.int64)
        assert 25*s*den*sum(mu)<2**63 and int(ay.max())*sum(map(int,fac))<2**63
        # One scalarized linear term in the half and a positive multiple of its self energy.
        # Holding all other coordinates fixed, a mass exchange is concave, guaranteeing an endpoint minimum.
        linear=(ay*fac[None,:,None]).sum(axis=1)
        self_term=int(mu[-1])*(den//s)*e
        vals=np.concatenate([(25*(linear[k:k+64]@y.T+self_term)).min(axis=1) for k in range(0,len(linear),64)])
        for k,v in enumerate(vals):scores[k]+=F(row['weight']*int(v),W*4*s*den*sum(mu))
        if i not in tested:n+=len(y);tested.add(i)
    assert min(scores)>1
    A0=sum(self_inverse);B0=sum(pair_inverse);assert len(self_inverse)==len(sharp)
    C0=A0+sum((2+self_inverse[a]+self_inverse[b])*g for (a,b),g in zip(pair_sites,pair_inverse))
    sharp_weight=F(0);self_weight=F(0);cross_weight=F(0)
    for r in packet['rows']:
        if 'anchor'in r:sharp_weight+=F(r['weight'],W)
        else:
            mu=r['mix'];self_weight+=F(r['weight']*mu[-1],W*sum(mu));cross_weight+=F(r['weight']*sum(mu[:-1]),W*sum(mu))
    assert sharp_weight+self_weight+cross_weight==1
    eps=min(scores)-1
    # If the physical expectation met 1+delta everywhere on this hull, the good
    # endpoint-pattern event has probability >=1-C0*delta. A sample at t=1/n
    # controls each mixed sharp-other coefficient using its nonnegative new diagonal.
    for n0 in range(3,10000):
        t=F(1,n0);delta=t*t;bad=C0*delta
        allowance=2*sharp_weight*delta+self_weight*delta+cross_weight*(delta+t*t)/(2*t*(1-t))
        if bad<1 and (1-bad)*(1+eps)>1+allowance:break
    else:raise AssertionError('no separated finite tolerance')
    assert all(('anchor'in r)or all(x==0 or a<=len(sharp)for a,x in enumerate(r['mix']))for r in packet['rows'])
    midpoints={tuple(sorted([sharp[a],sharp[b]]))for a,b in pair_sites}
    crossings=set();self_samples=set(sharp)
    for row in packet['rows']:
        if 'anchor'in row:
            a,b=row['anchor'];midpoints.add(tuple(sorted([sharp[a],sharp[b]])))
        else:
            if row['mix'][-1]:self_samples.add(row['i'])
            crossings.update((sharp[a],row['i'])for a,q in enumerate(row['mix'][:-1])if q)
    def cap(a,b,qt):
        sa,sb=int(S[a]),int(S[b]);n=qt.numerator;d=qt.denominator
        v=(d-n)*sb*V[a]+n*sa*V[b];v//=np.gcd.reduce(v);return tuple(map(int,v))
    sample=[cap(i,i,F(0))for i in sorted(self_samples)]+[cap(a,b,F(1,2))for a,b in sorted(midpoints)]+[cap(a,b,t)for a,b in sorted(crossings)]
    indiv=[]
    for vc in sorted(set(sample)):
        v=np.array(vc,np.int64);s=int(v.sum());assert 25*s*s < 2**63;z=2*nbits*v;rem=s-z.sum(axis=1)
        best=None;code=None
        for j in range(len(v)):
            keep=(nbits[:,j]==0)&(rem>=0)&(rem<=2*v[j]);hh=z[keep].copy();hh[:,j]+=rem[keep]
            fees=((hh@A)*hh).sum(axis=1)
            if not len(fees):continue
            k=int(fees.argmin());q=int(fees[k])
            if best is None or q<best:best=q;code=13*int(masks[keep][k])+j
        assert best is not None and 25*best<=4*s*s
        indiv.append({'capacity':list(vc),'half_code':code,'minimum_unordered':str(F(best,8*s*s))})
    return {'source_sha256':PINS[flag],'finite_capacity_sample_count':len(self_samples)+len(midpoints)+len(crossings),
            'distinct_physical_sample_capacities':len(indiv),'individually_optimal_original_half_witnesses':indiv,'pure_capacity_indices':sorted(self_samples),'midpoints':sorted(midpoints),'sharp_to_other_at_segment_parameter':sorted(crossings),
            'sharp_generators':sharp,'extra_generators':sorted(tested),
            'physical_self_gap_reciprocals':list(map(str,self_inverse)),'mandatory_pair_gap_reciprocals':list(map(str,pair_inverse)),
            'dual_weights_sharp_pair_other_self_and_cross':list(map(str,[sharp_weight,self_weight,cross_weight])),'A_self':str(A0),'B_pair':str(B0),'union_bound_coefficient':str(C0),
            'unrestricted_dual_minimum_good':str(min(scores)),
            'segment_parameter':str(t),'relative_energy_excess':str(delta),'bad_pattern_mass_upper':str(bad),
            'unconditional_dual_lower':str((1-bad)*min(scores)),'unconditional_dual_upper':str(1+allowance),
            'physical_unordered_minimax_strict_lower':str((1+delta)/50)}
if __name__=='__main__':print(json.dumps(audit(),indent=2))
