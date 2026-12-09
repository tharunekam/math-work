"""Certified physical clique bounds on the isolated symmetric C7 phase boxes.

At six or seven old hues every site is a circumcenter or has three named
spokes. High-precision deduplication of those rational-in-the-frame sites uses
the algebraic-integer separation proved in fixed-real-bank.md. Pair colors are
rounded outward and merged on overlap, which only increases the resulting bound.
"""
import itertools,json,sys
from collections import Counter
from flint import fmpz_poly,arb,acb,ctx
pairs=lambda n:itertools.combinations(range(n),2)
def sq(x,y):
    z=x-y
    return z.real*z.real+z.imag*z.imag
def frame(t,sign):
    z=acb(0,2*arb.pi()/5).exp()
    u=z*z;v=z**4;L=2-2*u.real;Q=u+t
    rad=L-Q.imag*Q.imag
    delta=rad.sqrt() if rad>0 else arb(0).union(abs(rad).sqrt())
    return [u,acb(Q.real+sign*delta),u.conjugate(),v,Q,Q.conjugate(),v.conjugate()],L
def clusters(values):
    order=sorted(range(len(values)),key=lambda i:float(values[i].mid()))
    # The caller uses these enclosures only for a conservative label count.
    out=[];idx={}
    for i in order:
        x=values[i]
        if out and out[-1].overlaps(x):out[-1]=out[-1].union(x)
        else:out.append(x)
        idx[i]=len(out)-1
    return out,idx
def solve(p,i,j,k,u,v,w):
    A,B,C=p[i],p[j],p[k]
    X,Y=B-A,C-A
    det=2*(X.real*Y.imag-X.imag*Y.real)
    if det.contains(0):raise ArithmeticError('unresolved reference determinant')
    f=sq(X,acb(0))+u-v;g=sq(Y,acb(0))+u-w
    return A+acb((f*Y.imag-g*X.imag)/det,(g*X.real-f*Y.real)/det)
def grade(f,row):
    ctx.prec=192
    lowroot=fmpz_poly(f).complex_roots()[row['index']][0]
    lo,D=frame(lowroot,row['side'])
    ctx.prec=22000
    roots=[x for x,e in fmpz_poly(f).complex_roots()]
    assert len(roots)<=24 and all(abs(x)<16 for x in roots) and abs(f[-1])<=16
    matching=[x for x in roots if x.overlaps(lowroot)]
    assert len(matching)==1
    hi,Dhi=frame(matching[0],row['side'])
    eps=arb(2)**(-19000)
    old=[];old_edges=[]
    for i,j in pairs(7):
        value=sq(hi[i],hi[j])
        for k,v in enumerate(old):
            if (value-v).contains(0):
                assert abs(value-v)<eps
                break
        else:old.append(value);old_edges.append((i,j))
    h=len(old)
    if h==8:
        return dict(hues=h,case='saturated-projection')
    assert h in (6,7)
    assert not any(v.contains(0) for v in old)
    diam=[j for j,v in enumerate(old) if (v-Dhi).contains(0)]
    assert len(diam)==1 and abs(old[diam[0]]-Dhi)<eps
    allowed=[i for i in range(h) if i not in diam]
    small=[sq(lo[a],lo[b]) for a,b in old_edges]
    room=8-h
    ctx.prec=192
    def potentially_external(q):
        profile=[sq(q,x) for x in lo]
        if any(d>D for d in profile):return False
        fresh=[d for d in profile if not any(d.overlaps(v) for v in small)]
        return len(clusters(fresh)[0])<=room
    raw=[]
    for i,j,k in itertools.combinations(range(7),3):
        for labels in [None,*itertools.product(allowed,repeat=3)]:
            u,v,w=[arb(0)]*3 if labels is None else [small[x] for x in labels]
            q=solve(lo,i,j,k,u,v,w)
            if labels is not None and not sq(q,lo[i]).overlaps(u):continue
            if potentially_external(q):raw.append((q,i,j,k,labels))
    bank=[];high_bank=[];tags=[]
    for q,i,j,k,labels in raw:
        ctx.prec=192
        candidates=[a for a,x in enumerate(lo+bank) if q.overlaps(x)]
        ctx.prec=22000
        u,v,w=[arb(0)]*3 if labels is None else [old[x] for x in labels]
        Q=solve(hi,i,j,k,u,v,w)
        same=False
        for a in candidates:
            U=(hi+high_bank)[a]
            if Q.overlaps(U):
                assert abs(Q-U)<eps
                same=True;break
        if same:continue
        bank.append(q);high_bank.append(Q);tags.append([i,j,k,labels])
    ctx.prec=192
    base=list(small)
    spokes=[[sq(x,y) for y in lo] for x in bank]
    edges=[[sq(x,y) for y in bank[:i]] for i,x in enumerate(bank)]
    flat=base+[s for line in spokes+edges for s in line]
    _,classes=clusters(flat)
    old_ids={classes[j] for j in range(h)}
    cursor=h
    def label(s):
        nonlocal cursor
        v=classes[cursor];cursor+=1;return v
    colors=[{label(q) for q in line}-old_ids for line in spokes]
    cross=[[label(q) for q in line] for line in edges]
    assert cursor==len(flat)
    best=0;nodes=0
    def dfs(chosen,remaining,used):
        nonlocal best,nodes
        nodes+=1;best=max(best,len(chosen))
        for j,i in enumerate(remaining):
            if len(chosen)+len(remaining)-j<=best:break
            extra=used|colors[i]|({cross[i][k] for k in chosen}-old_ids)
            if len(extra)<=room:dfs(chosen+(i,),remaining[j+1:],extra)
    dfs((),list(range(len(bank))),set())
    return dict(hues=h,room=room,templates=len(raw),bank=len(bank),clique_nodes=nodes,order_bound=7+best)
def run(boxes):
    special=[[5,-10,10,-5,1],[5,5,0,0,1]]
    result=[]
    for index,item in enumerate(boxes):
        f=item['f']
        if f in special:continue
        for row in item['frames']:
            if row['hues']==8:
                result.append(dict(index=index,root=row['index'],sign=row['side'],case='saturated-projection',hues=8))
                continue
            result.append(dict(index=index,root=row['index'],sign=row['side'],**grade(f,row)))
    return result
if __name__=='__main__':print(json.dumps(run(json.load(open(sys.argv[1]))),separators=(',',':')))
