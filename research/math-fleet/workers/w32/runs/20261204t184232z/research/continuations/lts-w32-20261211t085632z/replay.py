"""Independent arithmetic implementation by the same worker; no constructor imports."""
import json,itertools,math
from collections import Counter
from pathlib import Path
P=Path(__file__).parent

def sq(a):return sum(t*t for t in a)
def image(g,coord):
    c,d=g['center'];v,w=g['V']; x,y=coord
    return (c+v*x-w*y,d+w*x+v*y)
def distance(a,b):return sq(a)+sq(b)-2*(a[0]*b[0]+a[1]*b[1])
def powerset(k,r):return list(itertools.combinations(range(k),r))

out=[]
for r in json.loads((P/'results.json').read_text()):
    Q0=math.prod(r['R']+r['S']);ps=r['R']+r['S']+[x[0] for x in r['buffer_certificates']];Q=math.prod(ps)
    assert Q==r['Q'] and len(set(ps+r['aux']))==len(ps)+len(r['aux'])
    for p,t,h,s,a in r['buffer_certificates']:
        assert h%2 and h<2**s and p==h*2**s+1 and pow(a,(p-1)//2,p)==p-1 and t*t%p==p-1
    k=r['k'];d=k//2;I=powerset(k,d);J=powerset(k,d+1);N=len(I)
    assert N==len(J)==r['N']
    local=[]; W=[]; aux_checks=0; profile_checks=0; local_degree_checks=0
    for w in r['witness']:
        z=w['z'];q=w['q'];assert all(sq(t)==w['label'] for t in z)
        assert all((q*x-1,q*y)==tuple(zj) for (x,y),zj in zip(w['w'],z))
        for j,p in enumerate(r['aux']):
            t=next(t for t in range(1,p) if t*t%p==p-1)
            for l,(x,y) in enumerate(z):
                assert ((x+t*y)%p,(x-t*y)%p)==((-1%p,0) if j==l else (0,-1%p));aux_checks+=1
        def make(subset):return tuple(sum(z[i][a] for i in subset)+(d+1 if a==0 else 0) for a in (0,1))
        a0=[make(u) for u in I];b0=[make(u) for u in J]
        assert len(set(a0))==len(set(b0))==N
        prof={};positive={};localrows=[Counter() for _ in I];localcols=[Counter() for _ in J]
        for i,u in enumerate(I):
            for j,v in enumerate(J):
                coeff=tuple(int(t in u)-int(t in v) for t in range(k));s=distance(a0[i],b0[j]);profile_checks+=1
                if coeff in prof:assert prof[coeff]==s
                prof[coeff]=s
                for p,c in zip(r['aux'],coeff):assert (s%p!=0)==(c==1);aux_checks+=1
                ppos=tuple(t for t,c in enumerate(coeff) if c==1)
                if s in positive:assert positive[s]==ppos
                positive[s]=ppos;localrows[i][s]+=1;localcols[j][s]+=1
                if set(u)<=set(v):assert s==w['label']
        formula=1+sum(math.comb(k,t)*math.comb(k-t,t+1) for t in range(1,d+1))
        assert len(set(prof.values()))==formula==w['local']
        assert all(c[w['label']]>=d+1 for c in localrows+localcols);local_degree_checks+=2*N
        local.append(formula);W.append((a0,b0,w['label']))
    A=[];B=[];Agroup=[];Bgroup=[]
    for g in r['groups']:
        a0,b0,lab=W[g['type']];Agroup.append([image(g,t) for t in a0]);Bgroup.append([image(g,t) for t in b0]);A.extend(Agroup[-1]);B.extend(Bgroup[-1])
    n=len(A); assert n==len(B)==r['n'] and len(set(A))==len(set(B))==n and not set(A)&set(B)
    radius2=max(map(sq,A+B));assert radius2==r['radius2'] and radius2<Q**4
    buf=ps[len(r['R']+r['S']):];dmax=max(math.prod(s)**4 for s in itertools.combinations(buf,len(buf)//2+1))
    min_diam2=min(max(distance(x,y) for x,y in itertools.combinations(Bg,2)) for Bg in Bgroup)
    # All opposing-buffer words are checked. This is only the simple diameter test, not all obstructions.
    guaranteed=sum(math.prod(s)**4>4*radius2 for j in range(len(buf)+1) for s in itertools.combinations(buf,j))
    impossible_to_certify=sum(math.prod(s)**4<=min_diam2 for j in range(len(buf)+1) for s in itertools.combinations(buf,j))
    cnt=Counter();rev=[Counter() for _ in B];fwdmin=n;maxf=0;minshared=n;witness_edges=0;support_checks=0;valuation_checks=0
    for ai,a in enumerate(A):
        h=r['groups'][ai//N];row=Counter();target=sq(h['V'])*W[h['type']][2]
        for bi,b in enumerate(B):
            g=r['groups'][bi//N];q=r['witness'][g['type']]['q'];s=distance(a,b)
            assert s>0;row[s]+=1;rev[bi][s]+=1
            for j,p in enumerate(ps):
                assert (s%p==0)==(q%p==0 or h['h'][j]==g['h'][j]);support_checks+=1
                if h['h'][j]==g['h'][j]:
                    assert (s%(p*p)==0)==(q%p!=0);valuation_checks+=1
            if ai//N==bi//N and set(I[ai%N])<=set(J[bi%N]):
                assert s==target;witness_edges+=1
        cnt.update(row);fwdmin=min(fwdmin,len(row));maxf=max(maxf,max(row.values()));minshared=min(minshared,row[target])
    rmin=min(map(len,rev));rmax=max(max(c.values()) for c in rev)
    rshared=min(c[sq(r['groups'][j//N]['V'])*W[r['groups'][j//N]['type']][2]] for j,c in enumerate(rev))
    assert len(cnt)==r['palette'] and math.gcd(*cnt)==r['gcd']==1 and max(cnt.values())==r['global_max_fiber']
    assert (fwdmin,rmin,maxf,rmax,minshared,rshared)==tuple(r[s] for s in ['forward_min','reverse_min','forward_max_fiber','reverse_max_fiber','min_shared_forward','min_shared_reverse'])
    assert witness_edges==n*(d+1)
    assert guaranteed*(n//2**len(buf))<=len(cnt)
    o=dict(n=n,k=k,mode=r['mode'],mixed_pairs=n*n,support_checks=support_checks,valuation_checks=valuation_checks,auxiliary_checks=aux_checks,local_profile_checks=profile_checks,local_degree_checks=local_degree_checks,incidence_edges=witness_edges,palette=len(cnt),gcd=1,local_palettes=local,min_shared_forward=minshared,min_shared_reverse=rshared,min_pinned_forward=fwdmin,min_pinned_reverse=rmin,guaranteed_injective_buffer_words=guaranteed,buffer_words_failing_diameter_test_even_in_smallest_group=impossible_to_certify,buffer_words=2**len(buf),min_group_diameter_squared=str(min_diam2),largest_strict_majority_buffer_product_fourth=str(dmax),radius_squared=str(radius2),Q=str(Q))
    out.append(o);print({k:v for k,v in o.items() if not isinstance(v,str) or len(v)<30},flush=True)
(P/'replay-results.json').write_text(json.dumps(out,indent=2)+'\n')
