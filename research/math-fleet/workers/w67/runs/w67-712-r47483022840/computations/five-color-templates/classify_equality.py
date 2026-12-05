"""Classify positive-weight equality models from certified nonnegative leaves."""
import argparse, hashlib, itertools, json, math, subprocess
from pathlib import Path
def check(paths,supp,first_executable):
    qs=[]
    stdout=subprocess.check_output([str(first_executable.resolve()),*map(str,paths)],text=True)
    for line in stdout.splitlines():
        mask,*ray=map(int,line.split());qs.append((mask,ray))
    words=[w for w in itertools.combinations_with_replacement(range(5),3) if w[0]!=w[2]]
    for code,mask,root in json.loads(supp.read_bytes())['rows']:
        edges=[w for i,w in enumerate(words) if mask>>i&1]
        terms=[(len(set(itertools.permutations(w))),*w) for w in edges]
        def visit(rays,t):
            if t==0:
                for r in rays:
                    if r[4] and 5*sum(r)**3==9*sum(m*r[i]*r[j]*r[k] for m,i,j,k in terms):
                        return r
                return None
            p,q,h,left,right=t;u,v=rays[p],rays[q]
            if h is None:a,b=sum(v),sum(u)
            else:
                a=abs(sum(x*y for x,y in zip(h,v)));b=abs(sum(x*y for x,y in zip(h,u)))
            s=[a*x+b*y for x,y in zip(u,v)]
            r=tuple(x//math.gcd(*s) for x in s)
            lhs=list(rays);rhs=list(rays);lhs[p]=r;rhs[q]=r
            return visit(lhs,left) or visit(rhs,right)
        hit=visit([tuple(int(i<=j) for i in range(5)) for j in range(5)],root)
        if hit:qs.append((mask,hit))
    assert len(set(m for m,r in qs))==len(qs)
    cyclic={(0,0,1),(1,1,2),(0,2,2),(0,1,2)}
    refinements={}
    for p in itertools.product(range(3),repeat=5):
        if len(set(p))!=3:continue
        m=sum(1<<j for j,w in enumerate(words) if tuple(sorted(p[i] for i in w)) in cyclic)
        refinements.setdefault(m,p)
    rows=[]
    for m,r in sorted(qs):
        p=refinements.get(m)
        if p is not None:
            totals=[sum(x for i,x in enumerate(r) if p[i]==c) for c in range(3)]
            assert len(set(totals))==1
        rows.append({'mask':m,'positive_witness':r,'cyclic_refinement':p})
    return {'models':rows,'total':len(rows),'noncyclic':sum(z['cyclic_refinement'] is None for z in rows),
            'full_replay':'e42f1a8bc09b59f7921531e64cbf17bd37585344'}
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--exe',type=Path,required=True)
    a.add_argument('--supplement',type=Path,required=True);a.add_argument('parts',nargs='+',type=Path)
    q=a.parse_args();print(json.dumps(check(q.parts,q.supplement,q.exe)))
