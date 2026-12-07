"""Enumerate every pointwise-compatible sharp endpoint table and check an exact separating inequality."""
import json
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import numpy as np
from verify_deficient_cover import read,PINS
from verify_strict_joins import adjacent
D=Path(__file__).resolve().parent
def audit():
    packet=json.loads((D/'u2-all-common-tables-dual.json').read_bytes());flag=packet['flag']
    src=read(f'sharp-joins-{flag}.json',PINS[flag]);sharp=src['sharp'];V=np.array(src['extremeRays'],np.int64);S=V.sum(axis=1);sites=src['sites']
    A=np.array([[int(adjacent(i,j))for i in sites]for j in sites]);masks=np.arange(1<<len(sites));nbits=(masks[:,None]>>np.arange(len(sites)))&1
    def endpoints(i):
        v=V[i];z=2*nbits*v;rem=S[i]-z.sum(axis=1);points=[]
        for j in range(len(v)):
            keep=(nbits[:,j]==0)&(rem>=0)&(rem<=2*v[j]);q=z[keep].copy();q[:,j]+=rem[keep];points.append(q)
        y=np.unique(np.vstack(points),axis=0);assert np.all(y.sum(axis=1)==S[i]) and np.all((y>=0)&(y<=2*v))
        return y
    choices=[]
    for i in sharp:
        y=endpoints(i);c=25*((y@A)*y).sum(axis=1);assert np.min(c)==4*S[i]**2
        choices.append(y[c==4*S[i]**2])
    d=len(sharp);conn={}
    for a in range(d):
      for b in range(d):
        if a==b:continue
        cost=25*(choices[a]@A)@choices[b].T;target=4*S[sharp[a]]*S[sharp[b]];assert cost.min()<=target
        ok=cost<=target if cost.min()==target else np.ones_like(cost,dtype=bool)
        conn[a,b]=[sum(1<<int(i)for i in np.flatnonzero(v))for v in ok]
    def visit(dom,chosen):
        if not dom:yield [chosen[a]for a in range(d)];return
        l=min(dom,key=lambda x:(dom[x].bit_count(),x));mask=dom.pop(l)
        while mask:
            b=mask&-mask;x=b.bit_length()-1;mask^=b;sub={j:c&conn[l,j][x]for j,c in dom.items()}
            if all(sub.values()):yield from visit(sub,{**chosen,l:x})
    patterns=list(visit({i:(1<<len(v))-1 for i,v in enumerate(choices)},{}))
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
        vals=(25*((ay*fac[None,:,None]).sum(axis=1)@y.T+int(mu[-1])*(den//s)*e)).min(axis=1)
        for k,v in enumerate(vals):scores[k]+=F(row['weight']*int(v),W*4*s*den*sum(mu))
        if i not in tested:n+=len(y);tested.add(i)
    assert min(scores)>1
    return {'flag':flag,'source_sha256':PINS[flag],'sharp_extreme_rays':list(map(int,sharp)),'sharp_optimal_box_endpoints':[len(x)for x in choices],
            'all_endpoint_patterns_after_mandatory_zero_constraints':len(patterns),'sharp_pair_dual_cuts':direct,'distinct_nonsharp_test_generators':len(tested),'rational_dual_cuts':len(packet['rows']),
            'original_extension_box_endpoints':n,'exact_strict_lower_ratio':str(min(scores)),'ratios':[str(x)for x in scores]}
if __name__=='__main__':print(json.dumps(audit(),indent=2))
