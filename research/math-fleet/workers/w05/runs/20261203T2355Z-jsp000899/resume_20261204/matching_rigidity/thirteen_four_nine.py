"""Exclude the two-component partition of sizes four and nine."""
from collections import Counter
import sympy as sp
from thirteen_multi_algebra import rows,graph,angular_coordinates,trigpoly,model,unary,test,possible,x,y,z
from thirteen_two_eleven import hall,substitute
from thirteen_rank_lift import prove
import thirteen_path_three as pivots
import thirteen_path_projected as proj

def circular_path(ns,b):
    for start in range(13):
        if len(ns[start])!=1:continue
        q=[start]
        while True:
            neighbors=[v for v in ns[q[-1]] if v not in q]
            if len(neighbors)!=1:break
            q.append(neighbors[0])
        if len(q)!=9 or any(len(ns[i])!=2 for i in q[1:-1]):continue
        angles={b[ns[i][0]] for i in q[1:-1]}
        turns={((v-u)%13<(w-u)%13) for u,v,w in zip(q,q[1:],q[2:])}
        if len(angles)==len(turns)==1:return True
    return False

def wide(p,v):
    if p.is_zero:return True
    f=p.sqf_part();g=sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)
    return f.exquo(f.gcd(g)).count_roots(0,sp.Rational(3,5))>0

def last_cases(raw,r,F,G,b):
    target=[t for t,l,h,M in F if b[l]==b[h]==1 and tuple(b[j] for j in M)==(3,)]
    assert target and all(r[t]==(2,3) for t in target)
    descriptors={tuple(sorted((b[s[0]],b[u[0]])))
                 for t,s,u in G if len(s)==len(u)==1 and r[t]==(7,7)}
    assert {(1,3),(2,2)}<=descriptors
    for rank in (2,3):
        rr=dict(r);rr.update({t:(rank,rank) for t in target});a={}
        for t,old in raw.items():
            vals=Counter()
            for (i,j,h),c in old.items():
                k=(i-2*h,j+3*h) if rank==2 else (j,i,h)
                if any(k) and next(x for x in k if x)<0:k=tuple(-x for x in k)
                vals[k]+=c
            a[t]={k:c for k,c in vals.items() if c}
        eqs=model(rr,a)
        if eqs is None:continue
        if rank==2:assert test(eqs+hall(rr,a))==[]
        else:
            proj.possible=wide
            assert proj.check(z,eqs)==[]
            proj.possible=possible

def run():
    pivots.trigpoly=trigpoly;proj.trigpoly=trigpoly;proj.possible=possible
    C=Counter();tot=Counter()
    def binary(r,a):
        E=model(r,a)
        if E is None:return
        R=test(E) if E else None
        if R!=[]:R=test(E+hall(r,a))
        if R!=[]:
            assert R
            counts,unresolved=prove(R,a,r)
            assert not unresolved,unresolved
            C['real fiber checks']+=1
            tot.update(counts)
    for J,K,b,r,sz in rows('thirteen_four_nine_ranks.txt'):
        assert sz==(4,9)
        edges,ns,parents,A,F,G,starts=graph(J,K)
        if circular_path(ns,b):C['nine-site circular path']+=1;continue
        n=len(set(b))-1;raw=angular_coordinates(J,K,b);eqs=model(r,raw)
        if eqs is None:C['incompatible']+=1;continue
        if n==1:
            assert unary(eqs if eqs else hall(r,raw))==[]
            C['unary']+=1;continue
        if n==2:
            binary(r,raw);C['binary']+=1;continue
        assert n==3
        pairs={tuple(sorted(b[j] for j in U)) for t,U in A if len(U)==2 and r[t]==(3,3)}
        if pairs:
            assert pairs in [{(1,1)},{(1,2)}]
            binary(r,substitute(raw,next(iter(pairs))))
            C['angular sum']+=1;continue
        both={((b[l],tuple(b[j] for j in M),b[h]),r[t]) for t,l,h,M in F}
        if {((1,(2,),1),(3,3)),((1,(3,),1),(2,2))}<=both:
            C['strict sine inequality']+=1;continue
        pivot=pivots.find(eqs)
        if pivot is None:
            last_cases(raw,r,F,G,b);C['rank split']+=1;continue
        _,row,branches=pivot
        if set(branches)=={(x,3*y*z-1,z-y),(x,y*z-1,-y-z)}:p=x
        else:
            assert set(branches)=={(z,3*y*y+1,-2*y),(z,y*y-1,-2*y)}
            p=z
        assert proj.check(p,[v for v in eqs if v!=row])==[]
        C['rational pivot']+=1
    print('word tests',dict(C),flush=True)
    print('real isolation',dict(tot),flush=True)
if __name__=='__main__':run()
