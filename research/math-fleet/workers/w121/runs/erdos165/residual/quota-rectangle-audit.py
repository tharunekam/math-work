from itertools import combinations_with_replacement
from functools import lru_cache

def predicted(p,q,b):
    return max(p,q)+int(q>0 and ((p>q and 2*b==q) or (p==q and (q<=3 or q-2*b<=1))))

def rank_formula(rows,q):
    p=len(rows); best=p
    for U in range(1,1<<q):
        L=[i for i,a in enumerate(rows) if a&U==0]
        R=[i for i,a in enumerate(rows) if a&U==U]
        match={}
        def aug(i,seen):
            for j in R:
                if rows[i]&~rows[j] or j in seen: continue
                seen.add(j)
                if j not in match or aug(match[j],seen):
                    match[j]=i;return True
            return False
        m=sum(aug(i,set()) for i in L)
        best=max(best,U.bit_count()+len(L)+len(R)-m)
    return best

def rank_graph(rows,q):
    p=len(rows); n=2*p+q; adj=[0]*n
    def add(i,j):
        adj[i]|=1<<j;adj[j]|=1<<i
    for i,a in enumerate(rows):
        add(i,p+i)
        for j in range(q):add(i+p*((a>>j)&1),2*p+j)
    for i,a in enumerate(rows):
        for j,b in enumerate(rows):
            # row i label 1, row j label 0
            if a&~b==0:add(p+i,j)
    @lru_cache(None)
    def alpha(M):
        if not M:return 0
        vs=[v for v in range(n) if M>>v&1]
        iso=[v for v in vs if not adj[v]&M]
        if iso:return len(iso)+alpha(M^sum(1<<v for v in iso))
        v=max(vs,key=lambda v:(adj[v]&M).bit_count());T=M^(1<<v)
        return max(alpha(T),1+alpha(T&~adj[v]))
    return alpha((1<<n)-1)

def circular(p,q):
    if q==0:return [0]*p
    h=q//2
    return [sum(1<<((i+j)%q) for j in range(h)) for i in range(min(p,q))]+[sum(1<<j for j in range(h))]*max(0,p-q)

def double_star(p,q):
    h=(q-1)//2; B=(1<<h)-1; j0=h
    rows=[B]+[B|(1<<j) for j in range(h,q)]+[(B^(1<<i))|(1<<j0) for i in range(h)]
    assert len(rows)==q+1<=p
    return rows+[B]*(p-len(rows))

def extend(rows,q,const,idx):
    m=1<<q; return [a|(m if const else 0) for a in rows]+[rows[idx]|(0 if const else m)]

def square(q):
    assert q>=4
    rows=[1,2,5,11];d=4
    while d+2<=q:
        b=d//2-1
        idx=next(i for i,a in enumerate(rows) if a.bit_count()==b+1)
        rows=extend(rows,d,1,idx);d+=1
        idx=next(i for i,a in enumerate(rows) if a.bit_count()==b+1)
        rows=extend(rows,d,0,idx);d+=1
    if d<q:
        b=d//2-1; idx=next(i for i,a in enumerate(rows) if a.bit_count()==b)
        rows=extend(rows,d,0,idx)
    return rows

def construct(p,q,b):
    if not q:return [0]*p
    if predicted(p,q,b)==max(p,q)+1 or p<q:return circular(p,q)
    if p>q:return double_star(p,q)
    return square(q)

if __name__=='__main__':
    ntests=0; ncases=0; mtests=0
    # Exhaustive unordered multisets of row masks (row permutation does not change rank).
    for q in range(0,5):
      for p in range(0,6):
       for b in range(q//2+1):
        choices=[r for r in range(1<<q) if b<=r.bit_count()<=q-b]
        best=p+q; count=0
        for rows in combinations_with_replacement(choices,p):
            a=rank_formula(rows,q)
            direct=rank_graph(rows,q)
            if a!=direct:raise AssertionError((p,q,b,rows,a,direct))
            best=min(best,a);count+=1
        assert best==predicted(p,q,b),(p,q,b,best,predicted(p,q,b))
        ntests+=count;ncases+=1
    for q in range(0,12):
     for p in range(0,13):
      for b in range(q//2+1):
       rows=construct(p,q,b)
       assert len(rows)==p and all(b<=r.bit_count()<=q-b for r in rows)
       a=rank_formula(rows,q)
       assert a==predicted(p,q,b),(p,q,b,rows,a,predicted(p,q,b))
       mtests+=1
    print(dict(exhaustive_cases=ncases,exhaustive_row_multisets=ntests,construction_cases=mtests,passed=True))
