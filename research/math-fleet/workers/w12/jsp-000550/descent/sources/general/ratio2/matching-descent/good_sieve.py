"""Necessary simultaneous degree-one elliptic restrictions on the finite covering classes."""
from collections import defaultdict
from pathlib import Path
import ast,json
base=Path(__file__).resolve().parent
classes=json.loads((base/'combined.json').read_text())
def span(vs):
    ss={0}
    for x in vs:ss.update(v^x for v in ss.copy())
    return sorted(ss)
candidates=[span(k['basis']) for k in classes]
directions={};data=defaultdict(list)
for ln in (base/'good.txt').read_text().splitlines():
    if ln.startswith('DIRECTIONS '):
        p,k,ds=ast.literal_eval(ln[11:]);directions[p,k]=set(ds)
    if ln.startswith('GOOD '):
        p,k,j,g,q,co,rs=ast.literal_eval(ln[5:]);data[p,k].append((g,q,co,rs))
def iv(x,p):return pow(x%p,-1,p)
def val(f,x,p):
    y=0
    for a in reversed(f):y=(y*x+a)%p
    return y
def center(t,p):
    if t==p:return True
    return any(((t**5-2)*x**4-5*(t**3-2)*x*x+4*(t-2))%p==0 for x in range(p))
def table(p,k,embedding,ds):
    g,q,co,roots=embedding
    a2,a4,a6=co;t0=(-18 if k==1 else 18)%p
    assert val(g,0,p)==q*q%p and q
    sq=defaultdict(list)
    for z in range(p):sq[z*z%p].append(z)
    rs=[r for r,m in roots]
    assert sorted(rs)==[r for r in range(p) if val([a6,a4,a2,1],r,p)==0]
    dbl=defaultdict(set);dbl[None].add(0)
    for x in range(p):
        rhs=val([a6,a4,a2,1],x,p)
        for y in sq.get(rhs,[]):
            if y==0:P=None
            else:
                s=(3*x*x+2*a2*x+a4)*iv(2*y,p)%p
                x2=(s*s-a2-2*x)%p;P=x2,(s*(x-x2)-y)%p
            cl=0
            for j,r in enumerate(rs):
                v=(x-r)%p if r!=x else (3*r*r+2*a2*r+a4)%p
                assert v
                if not sq.get(v):cl|=1<<j
            dbl[P].add(cl)
    dirs=defaultdict(set)
    a,b,c,d,e=g[4],g[3],g[2],g[1],g[0]
    for t in ds:
        point=[]
        if t==p:
            for w in sq.get(a,[]):point.append((2*q*w%p,(q*b+d*w)%p))
        else:
            z=(9*t-t0)%p
            for w in sq.get(val(g,z,p),[]):
                if z==0:
                    if w==q:P=None
                    else:
                        x=(d*d*iv(4*q*q,p)-c)%p
                        P=x,(-d*x-2*q*q*b)*iv(2*q,p)%p
                else:
                    x=(2*q*(w+q)+d*z)*iv(z*z,p)%p
                    P=x,((x*x-4*q*q*a)*z-d*x-2*q*q*b)*iv(2*q,p)%p
                point.append(P)
        for P in point:
            assert P is None or P[1]**2%p==val([a6,a4,a2,1],P[0],p)
            for cl in dbl[P]:dirs[cl].add(t)
    return [m for r,m in roots],dirs
high=defaultdict(list)
for ln in (base/'high.txt').read_text().splitlines():
    if ln.startswith('HIGH '):
        l,k,j,f,r,z0,z1=ast.literal_eval(ln[5:]);high[l,k].append(([r],{0:set(z0),1:set(z1)}))
survive={1:set(candidates[0]),2:set(candidates[1])};receipt=[]
for p,k in sorted(directions):
    ds={t for t in directions[p,k] if center(t,p)}
    projected=[table(p,k,v,ds) for v in data[p,k]]+high[p,k]
    control_input={1:[(-1,2,9625876),(-16,5,10018860)],2:[(1,2,9003468),(-4,1,15016040),(8,7,13975888),(-10,13,6701212)]}
    for num,den,mask in control_input[k]:
        t=num*pow(den,-1,p)%p if den%p else p
        if t not in ds:continue
        for rows,dirs in projected:
            cl=sum(((mask&r).bit_count()%2)<<j for j,r in enumerate(rows))
            assert t in dirs[cl],("known normalized half",p,k,num,den)
    was=set(survive[k])
    for mask in was:
        ss=set(ds)
        for rows,dirs in projected:
            code=sum(((mask&r).bit_count()%2)<<j for j,r in enumerate(rows))
            ss &= dirs[code]
        if k==2 and mask==13975888:
            control_t=8*pow(7,-1,p)%p if p!=7 else p
            assert control_t in ss,(p,mask,control_t,ss)
        if not ss:survive[k].remove(mask)
    if was!=survive[k]:print(p,k,len(was),'->',len(survive[k]),flush=True)
    receipt.append([p,k,len(ds),len(projected),sorted(was-survive[k]),len(survive[k])])
print('FINAL',survive)
(base/'good_sieve.json').write_text(json.dumps(dict(steps=receipt,surviving={k:sorted(z) for k,z in survive.items()}),indent=2)+'\n')
