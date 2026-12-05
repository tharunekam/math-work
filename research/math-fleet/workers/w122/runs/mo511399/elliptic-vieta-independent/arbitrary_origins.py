"""Exhaust arbitrary rational origins with ≥6 marks by exact rational-divisor clique certificates."""
from math import gcd,lcm,prod,isqrt
from fractions import Fraction as F
from collections import Counter
import json,itertools
from sintegral import D,curves,pool

def find(closed,R,stats,records,minsize):
    e0,e1,e2=sorted(R);zz=sorted(t for t in closed if t>e2)
    stats['oriented_charts']+=1
    if len(zz)<minsize:return
    cnt=len(zz)
    adj=[set() for _ in zz]
    for i,j in itertools.combinations(range(cnt),2):
        z,w=zz[i],zz[j]
        if gcd(z-e0,w-e0)>e2-e0 and gcd(z-e1,w-e1)>e2-e1:
            adj[i].add(j)
    stats['edges']+=sum(map(len,adj))
    def clique(idx,more):
        if len(idx)<minsize:
            for at,i in enumerate(more):
                if len(idx)+len(more)-at<minsize:break
                nxt=[j for j in more[at+1:] if j in adj[i]]
                if len(idx)+1+len(nxt)>=minsize:clique(idx+[i],nxt)
            return
        stats['cliques']+=1
        # If z is a mark, (z-e_j)/(u-e_j) is a positive integer. Hence
        # u-e_j divides all z-e_j, and its positive integer quotient with
        # their gcd is strictly less than gcd_i(z_i-e_j)/(e2-e_j).
        Z=[zz[i] for i in idx]; limits=[]
        for er in (e0,e1):
            g=gcd(*(z-er for z in Z))
            limits.append(((g-1)//(e2-er),g,er))
        nmax,g,er=min(limits);stats['max_n']=max(stats['max_n'],nmax)
        for n in range(1,nmax+1):
            u=F(g,n)+er
            if u>=Z[0]:continue
            if not all(((z-e)/(u-e)).denominator==1 for z in Z for e in (e0,e1,e2)):continue
            h=lcm(*(int((u-e)*n) for e in (e0,e1,e2)))/F(n)
            slopes=tuple(sorted(int(h/(u-e)) for e in (e0,e1,e2)))
            X=[(z-u)/h for z in Z]
            if any(x.denominator!=1 for x in X):continue
            xs=[int(x) for x in X]
            if all(isqrt(v:=prod(a*x+1 for a in slopes))**2==v for x in xs):
                records.setdefault(slopes,set()).update(xs);stats['positive_configurations']+=1
    clique([],list(range(cnt)))

def main():
    models={}
    for src in sorted(D.glob('sIntegralPoints__*.txt')):
        for label,cf,xs in curves(src):
            roots=sorted(k for k,y in xs.items() if y==0)
            if len(roots)!=3:continue
            models.setdefault((label,cf),(roots,{}))[1].update(xs)
    results={}
    for need in (6,5,4,3):
        stats=Counter();out={}
        for (label,cf),(roots,xs) in models.items():
            expanded=pool(xs,cf)
            for pole in [None]+roots:
                R=roots if pole is None else [F(0)]+[1/(r-pole) for r in roots if r!=pole]
                X={x for x in expanded if x not in roots}
                if pole is not None: X={1/(x-pole) for x in X}
                den=lcm(*(x.denominator for x in (*X,*R)))
                T=[int(x*den) for x in X];res=[int(e*den) for e in R]
                for s in (1,-1):find([s*x for x in T],[s*e for e in res],stats,out,need)
        print(need,dict(stats),sorted([(len(x),k,sorted(x)) for k,x in out.items()],reverse=True)[:4],flush=True)
        results[str(need)]={'stats':dict(stats),'all_chart_unions':[{ 'abc':k,'x':sorted(x)} for k,x in sorted(out.items())]}
    (D/'arbitrary-origin-results.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main()
