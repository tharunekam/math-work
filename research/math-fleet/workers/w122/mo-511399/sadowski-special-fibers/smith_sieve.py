"""Compute the possible local contents of a parametrized primitive conic point."""
from functools import reduce
from math import gcd,prod
from pathlib import Path
import json
from sympy import factorint,sqrt_mod
def roots(polys,p):
    rows=[[a%p for a in row] for row in polys]
    f=next(v for v in rows if any(v))
    a,b,c=f
    if p==2:cand=[0,1]
    elif a:
        cand=[(int(v)-b)*pow(2*a,-1,p)%p for v in sqrt_mod((b*b-4*a*c)%p,p,all_roots=True)]
    elif b:cand=[-c*pow(b,-1,p)%p]
    else:cand=[]
    return {x for x in cand if all((a*x*x+b*x+c)%p==0 for a,b,c in rows)}
def translated(forms,j,p):return [[a*p*p,(2*a*j+b)*p,a*j*j+b*j+c] for a,b,c in forms]
def local_contents(mat,p,bound):
    out=set()
    def walk(fs,base):
        g=reduce(gcd,sum(fs,[]));pk=1
        while g%p==0:pk*=p;g//=p;base+=1
        assert base<=bound
        fs=[[v//pk for v in f] for f in fs]
        zs=roots(fs,p)
        if len(zs)<p:out.add(base)
        if base==bound:
            assert not zs
            return
        for z in zs:walk(translated(fs,z,p),base)
    walk(mat,0)
    walk(translated([f[::-1] for f in mat],0,p),0)
    return sorted(out)
def apply(r):
    m=r['matrix'];fs=factorint(r['H'])
    pieces=[[int(p),local_contents(m,int(p),int(e))] for p,e in fs.items()]
    xs=[1]
    for p,vs in pieces:xs=[q*p**v for q in xs for v in vs]
    q=r['gcd_bound'];hs=[h for h in range(1,1+int(q**.5)) if q%(h*h)==0]
    a,b=[r['coefficients'][i] for i in r['pair']];c=r['content']
    valid={((b-a)*g*g)//(c*h*h) for g in xs for h in hs if (b-a)*g*g%(c*h*h)==0}
    ns=sorted(valid&set(r['remaining_rhs']))
    return dict(id=r['id'],squarefree=r['squarefree'],smith=r['H'],local_content=pieces,possible_G=sorted(xs),remaining_rhs=ns)
if __name__=='__main__':
    root=Path(__file__).resolve().parent;rows=[apply(r) for r in map(json.loads,(root/'fiber-thue-9932.jsonl').read_text().splitlines())]
    (root/'smith-sieve-9932.jsonl').write_text(''.join(json.dumps(s,separators=(',',':'))+'\n' for s in rows))
    print('classes',len(rows), 'rhs',sum(len(r['remaining_rhs']) for r in rows))
    print([(r['id'],len(r['possible_G']),len(r['remaining_rhs'])) for r in rows],flush=True)
