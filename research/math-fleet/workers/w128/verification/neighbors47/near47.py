"""Certify the 58-position union around every length-32 selection with at least 17 points."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,time,gzip
here=Path(__file__).resolve().parent
SIZE=58
edges=[(sum(1<<(a+k*d) for k in range(4)),a,d) for d in range(1,(SIZE-1)//3+1) for a in range(SIZE-3*d)]
caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18]
def all_masks(n,k):
    ends=[[(1<<(x-d))|(1<<(x-2*d))|(1<<(x-3*d)) for d in range(1,x//3+1)] for x in range(n)]
    out=[]
    def visit(x,code,left):
        if left==0:
            out.append(code);return
        if n-x==0 or caps[n-x]<left:return
        visit(x+1,code,left)
        if all(code&t!=t for t in ends[x]):visit(x+1,code|1<<x,left-1)
    visit(0,0,k)
    return sorted(out)
def one(mask,offset,upper):
    fix=((1<<32)-1)<<offset;yy=mask<<offset;nn=fix^yy
    rows=[(q,a,d) for q,a,d in edges if not q&nn]
    nodes=0
    def visit(yes,no):
        nonlocal nodes
        nodes+=1
        if nodes>100000:raise RuntimeError((mask,nodes))
        needed=SIZE-upper-no.bit_count()
        if needed<=0:return ['p']
        opts={}
        for q,a,d in rows:
            if q&no:continue
            rest=q&~yes
            if not rest:return ['c',a,d]
            if rest not in opts:opts[rest]=[a,d]
        used=0;terms=[]
        options=sorted(opts,key=lambda q:(q.bit_count(),q))
        freq={i:0 for i in range(SIZE) if not (yes|no)>>i&1}
        for q in options:
            if not q&used:
                terms.append(opts[q]);used|=q
                if len(terms)>=needed:return ['p',*terms]
            bits=q;weight=100//q.bit_count()**2
            while bits:
                bit=bits&-bits;bits^=bit;freq[bit.bit_length()-1]+=weight
        # A forced single at this point guarantees a conflict in one child.
        pivot=max(freq,key=lambda q:(freq[q],q));bit=1<<pivot
        return ['s',pivot,visit(yes|bit,no),visit(yes,no|bit)]
    return visit(yy,nn),nodes
def check(tree,mask,off,upper):
    fix=((1<<32)-1)<<off;yy=mask<<off;nn=fix^yy
    def visit(t,yes,no):
        if t[0]=='s':
            _,i,aa,bb=t;assert 0<=i<SIZE and ((yes|no)>>i&1)==0
            return visit(aa,yes|1<<i,no)+visit(bb,yes,no|1<<i)+1
        if t[0]=='c':
            _,a,d=t;assert a>=0 and d>0 and a+3*d<SIZE and all(yes>>(a+j*d)&1 for j in range(4))
            return 1
        assert t[0]=='p' and no.bit_count()+len(t)-1>=SIZE-upper
        used=no
        for a,d in t[1:]:
            assert a>=0 and d>0 and a+3*d<SIZE
            q=sum(1<<(a+j*d) for j in range(4));res=q&~yes
            assert not res&used
            used|=res
        return 1
    return visit(tree,yy,nn)
if __name__=='__main__':
    masks=sorted(all_masks(32,17)+all_masks(32,18))
    assert len(masks)==len(set(masks))==8081
    profile=Counter();cases=[]
    for i,m in enumerate(masks):
        tree,size=one(m,0,30)
        assert check(tree,m,0,30)==size
        profile[size]+=1;cases.append((m,tree))
        if i%1000==0:print(i,max(profile),flush=True)
    # The last length-32 block reaching 18 restricts its left 26 positions by the stronger cap.
    right=[]
    for m in all_masks(32,18):
        tree,size=one(m,26,29);assert check(tree,m,26,29)==size
        right.append((m,tree))
    data={'scope':'Conditional numerical packing certificates. A formal completeness proof for all masks of cardinality 17 or 18 is required for the 47 bound.','width32_at_least17':cases,'width32_exact18_at_right':right}
    raw=json.dumps(data,separators=(',',':')).encode()
    (here/'near47-cases.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    print('complete',len(cases),len(right),'total nodes',sum(k*v for k,v in profile.items()),'maximum',max(profile),len(raw),flush=True)
