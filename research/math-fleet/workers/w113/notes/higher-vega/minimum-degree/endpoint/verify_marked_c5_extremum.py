"""Certify the extremal half on all 30k-vertex marked five-cycle images."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from verify_tight_cycle_c5_family import construction, integer_domain, minimum_on_integers


HERE = Path(__file__).resolve().parent
SHIFTED = (0,1,1,0,-2)
BALANCED = (0,0,0,0,0)


def template_capacities(k,d):
    c = [6*k+x for x in d]
    q = 2*k-d[4]//2
    return [1]*6 + [c[0]-1,q-1,q-1,c[1]-2*q,q-1,c[2]-2*q,q-1,c[3]-1,c[4]]


def target(k):
    return max(18*k*k-7*k+2, 18*k*k-6*k)


def shifted_lower():
    _,_,_,rows,_=construction()
    w=template_capacities(1,SHIFTED)
    W=template_capacities(2,SHIFTED)
    lin=[(2*x-y,y-x) for x,y in zip(w,W)]
    assert all(a+b>=0 and b>=0 for a,b in lin)
    for i,adj in enumerate(rows):
        D0,D1 = [sum(lin[j][p] for j in range(15) if adj>>j&1) for p in (0,1)]
        assert D1>=10 and D0+D1>=10
    mass0,mass1,E0,E1,E2=([0]*(1<<15) for _ in range(5))
    tested=0
    pieces=set()
    attained=False
    for full in range(1<<15):
        if full:
            top=full & -full
            j=top.bit_length()-1
            prev=full^top
            inside=prev & rows[j]
            a,b=lin[j]
            mass0[full],mass1[full]=mass0[prev]+a,mass1[prev]+b
            E0[full]=E0[prev]+a*mass0[inside]
            E1[full]=E1[prev]+a*mass1[inside]+b*mass0[inside]
            E2[full]=E2[prev]+b*mass1[inside]
        r,s=-mass0[full],15-mass1[full]
        for j,adj in enumerate(rows):
            if full>>j&1:
                continue
            domain=integer_domain(r,s,*lin[j])
            if domain is None:
                continue
            tested+=1
            nb=full & adj
            pol=(E0[full]+r*mass0[nb], E1[full]+r*mass1[nb]+s*mass0[nb],
                 E2[full]+s*mass1[nb])
            pieces.add((*pol,*domain))
            if (full,j)==(7253,14):
                assert (r,s)==(-1,3) and pol==(0,-6,18) and domain==(1,None)
                attained=True
    assert attained
    for c,b,a,lo,hi in pieces:
        assert minimum_on_integers(c,b+6,a-18,lo,hi)>=0
    return dict(capacities=lin, already_integral_endpoint=True, endpoint_policies=tested,
                tagged_quadratics=len(pieces), attaining_full=7253, pivot=14,
                pivot_mass='3k-1', optimum='18k^2-6k')


def actual_template(k,d):
    if min(template_capacities(k,d)) < 0:
        return None
    q=2*k-d[4]//2
    c=[6*k+x for x in d]
    best=10**12
    for edge in range(5):
        other=(edge+1)%5
        isolated=(edge+3)%5
        for full,pivot in ((edge,other),(other,edge)):
            r=15*k-c[full]-c[isolated]
            if r<=0 or r>c[pivot]:
                return 0
            removed=0
            if edge in (0,2):
                center, leaf_colour = (0,1) if edge==0 else (3,2)
                leaves=c[leaf_colour]-2*q
                removed=min(r,leaves) if full==center else leaves
            if edge==1:
                removed=q*min(2,r)+min(max(0,r-2),2*q-2)
            best=min(best,c[full]*r-removed)
    return best


def census():
    statistics=Counter()
    tails=[]
    largest=0
    for d0 in range(-47,48):
        for d3 in range(-47,48):
            for d4 in range(-46,47,2):
                d = (d0,-d3-d4//2,-d0-d4//2,d3,d4)
                if max(map(abs,d))>47:
                    continue
                statistics['integer_colour_profiles']+=1
                thresholds=[]
                residuals=[]
                K=6*max(map(abs,d))+4
                for e in range(5):
                    m=(e+3)%5
                    for f in (e,(e+1)%5):
                        L,C=3*d[f]+6*d[m],d[f]*(d[f]+d[m])
                        if L>6:
                            thresholds.append(max(1,(-C)//(L-6)+1))
                        elif L==6 and C>0:
                            thresholds.append(1)
                        # For k>=K both stars can lose all their leaves, and
                        # the exposed central pair has 2<=r<=2q.
                        if e in (0,2):
                            u=1 if e==0 else 2
                            l,c=2,d[u]+d4
                        elif e==1:
                            l,c=7,-d4-d[f]-d[m]-2
                        else:
                            l,c=0,0
                        residuals.append((L+l,C+c))
                if thresholds:
                    T=min(thresholds)
                else:
                    T=K
                    best=sorted(residuals,key=lambda v:(v[0]*K+v[1],v[0]),reverse=True)[0]
                    L,C=best
                    if d==SHIFTED:
                        assert L==6 and C==0
                    else:
                        assert L>=6 and (L-6)*K+C>0
                    tails.append(dict(deviation=d,from_k=K,linear=L,constant=C))
                largest=max(largest,T)
                for k in range(1,T):
                    statistics['remaining_finite_checks']+=1
                    val=actual_template(k,d)
                    if val is None:
                        continue
                    statistics['feasible_finite_checks']+=1
                    assert val<=target(k),(k,d,val)
                    if val==target(k):
                        assert (d==BALANCED and k<=2) or (d==SHIFTED and k>=2)
                        statistics['finite_equality_profiles']+=1
    return dict(counts=dict(statistics),threshold_max=largest,exact_tails=tails)


def main():
    original=HERE/'verify_tight_cycle_c5_family.py'
    assert sha256(original.read_bytes()).hexdigest()=='d765f7b816d6ec1782ab4a0194de1f39afdf70598782dfa3a31def3e3172fff0'
    r=subprocess.run([sys.executable,'-B',str(original)],capture_output=True,check=True)
    assert r.stdout==(HERE/'tight-cycle-c5-replay.json').read_bytes()
    print(json.dumps(dict(balanced_replay_sha256=sha256(r.stdout).hexdigest(),
                          shifted=shifted_lower(),colour_census=census(),
                          answer='max(18k^2-7k+2,18k^2-6k)'),sort_keys=True,indent=2))


if __name__=='__main__':
    main()
