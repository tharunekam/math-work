"""Allocate the layered five-phase headers locally, then compare the exact
physical marked trees against the earlier unequal-length schedule. No search.
Only intentional dependence on a *future* profile: B uses AB-X selectors after
its flat quota; C uses AC/BC-X selectors after its two quotas."""
from coherent_flat_one import signature
from coherent_flat_three import coherent_schedule

F,S,T=1,2,3

def tree(stream):
    root=[]
    for gap,mask in stream:
        if gap in (0,3): root.append([])
        if gap in (0,2,3): root[-1].append([])
        root[-1][-1].append(mask)
    return root

def Xshape(x):
    return tree(zip((0,*x),(1,)*(len(x)+1)))

def projected_shapes(physical):
    def select(t,mask):
        return [[[1 for v in block if v&mask] for block in sup
                 if any(v&mask for v in block)] for sup in t if any(v&mask for b in sup for v in b)]
    return select(physical,F),select(physical,S)

def local_plan(mode,n,m):
    if mode=='multiple':
        assert n>=3 and m>=3
        return [(T,'initial')]+[(F,'')]*(n-3)+[(T,'FS')]+[(S,'')]*(m-3)+[(T,'SF')]
    if mode=='single':
        assert n==m==2
        return [(T,'initial'),(T,'single-tail')]
    if mode=='initial':
        assert n>=2 and m>=2
        return [(T,'double')]+[(S,'')]*(m-2)+[(T,'SF')]+[(F,'')]*(n-2)
    if mode=='single-tail':
        assert n>=2 and m>=2
        return [(F,'')]*(n-2)+[(T,'FS')]+[(S,'')]*(m-2)+[(T,'SF')]
    if mode=='double':
        assert n>=2 and m>=2
        return [(T,'')]+[(F,'')]*(n-2)+[(T,'')]+[(S,'')]*(m-2)
    if mode=='FS':
        return [(F,'')]*(n-1)+[(T,'FS')]+[(S,'')]*(m-1)
    if mode=='SF':
        return [(S,'')]*(m-1)+[(T,'SF')]+[(F,'')]*(n-1)
    raise ValueError(mode)

def recolor(t,m):
    if isinstance(t,list): return [recolor(c,m) for c in t]
    return m

def a_headers(x,y,mode):
    if not isinstance(x,list): return T
    plan=local_plan(mode,len(x),len(y))
    a,b=iter(x),iter(y)
    out=[]
    for m,sub in plan:
        if m==F: out.append(recolor(next(a),F))
        elif m==S: out.append(recolor(next(b),S))
        else: out.append(a_headers(next(a),next(b),sub))
    assert next(a,None) is None and next(b,None) is None
    return out

def b_headers(xbc,h,na,a,s):
    # na is the flat Y_AB quota observed at the shared level-h header.
    B=Xshape(xbc)
    prefix=recolor(B[:-1],S)
    last=B[-1]
    if h==1:
        inner=recolor(last[:-1],S)
        raw=[S]*(len(last[-1])-2)+[F]*a+[T]+[F]*(s-a-1)+[T]+[F]*(na-s-1)
        return prefix+[inner+[raw]]
    assert h==2 and len(last)>=2
    first=[T]+[S]*(len(last[0])-1)
    final=[T]+[S]*(len(last[-1])-1)
    return prefix+[[*[ [F] for _ in range(a)],first,*recolor(last[1:-1],S),
                    *[[F] for _ in range(s-a-1)],final,*[[F] for _ in range(na-s-1)]]]

def c_headers(h,nc,nd,p,t,q):
    raw=[S]*p+[T]+[F]*(q-1)+[S]*(t-p-1)+[T]+[F]*(nc-q-1)+[S]*(nd-t-1)
    return [[raw]] if h==1 else [[[m] for m in raw]]

def verify(xs,h):
    ab,ac,bc=xs
    sig=signature(ab)
    assert sig==signature(ac)==signature(bc) and sig[:5]==(3,1,1,2,2)
    a=ab.index(2); q=ac.index(3); r=max(ac[q+1:])
    s=max(i for i,v in enumerate(ab) if v==(3 if r==3 else 2))
    if h==1: p=len(bc)-2;t=len(bc)-1
    else:
        p=max(i for i,v in enumerate(bc) if v==3)
        t=max(i for i,v in enumerate(bc) if v==2)
    out=[a_headers(Xshape(ab),Xshape(ac),'multiple' if sig[-1] else 'single'),
         b_headers(bc,h,len(ab),a,s),c_headers(h,len(ac),len(bc),p,t,q)]
    cert,branch=coherent_schedule(*xs,h)
    assert 'five phases' in branch
    for i,shape in enumerate(out):
        actual=tree((g,m) for a,m,g in cert if a==i)
        assert shape==actual,(i,shape,actual)
    return {'height':h,'AB':len(ab),'AC':len(ac),'BC':len(bc),'multiple_max':sig[-1]}

def word(block_sizes):
    x=[]
    for i,sb in enumerate(block_sizes):
        for j,n in enumerate(sb):
            if x or i or j:
                x.append(3 if j==0 else 2)
            x.extend([1]*(n-1))
    return tuple(x)

def check():
    fixtures=[
      ((1,2,3,2,1),(1,1,1,2,1,3,2,2,1),(1,2,3,1,2,1,1)),
      ((1,2,3,1,3,2,1),(1,2,1,3,2,3,2,1),(1,2,3,3,2,1)),
      tuple(word(s) for s in ([[8,9,1,2],[2,1,4,8]],[[2,1,7],[4,1,2]],[[5,1],[8,9,1,3]])),
      tuple(word(s) for s in ([[5,3,6],[8,2],[4,4,2],[1,4],[2,8]],
                              [[2,7],[4,5,4],[8,4,5]],
                              [[5,2,6],[3,5],[1,8,2],[1],[4,4],[1,1,2]]))]
    return [verify(x,h) for x in fixtures for h in (1,2)]
if __name__=='__main__':
    import json
    print(json.dumps(check(),indent=2))
