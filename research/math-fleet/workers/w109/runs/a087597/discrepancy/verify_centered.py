"""Cross-check the entire centered-line classification through denominator 100."""
from collections import defaultdict, deque, Counter
from fractions import Fraction
from math import isqrt
import json
from sympy import primerange


def reversed_graph(u, v):
    p, q = u*u, v*v
    target = (p-q)//8
    ends = {(a, target) for a in range(10)}
    incoming = {}
    outgoing = defaultdict(set)
    todo = deque(ends)
    while todo:
        s = todo.pop()
        if s in incoming:
            continue
        a, k = s
        incoming[s] = set()
        for b in range(10):
            h, rem = divmod(k - q*abs(a-b) + p*a, 10)
            if rem or not -q <= h <= p:
                continue
            old = b, h
            incoming[s].add(old)
            outgoing[old].add(s)
            todo.append(old)
    begins = {(b, -p*b) for b in range(1, 10)} & incoming.keys()
    reachable = set()
    todo = deque(begins)
    while todo:
        s = todo.pop()
        if s not in reachable:
            reachable.add(s)
            todo.extend(outgoing[s])
    return begins, ends & reachable, {s: incoming[s]&reachable for s in reachable}


def index_pair(m, u, v):
    w = isqrt(8*m+1)
    if w*w != 8*m+1 or w%v:
        return None
    n, j = (w-1)//2, (u*(w//v)-1)//2
    word = str(m)
    d = int('0'+''.join(str(abs(int(a)-int(b))) for a,b in zip(word,word[1:])))
    assert j*(j+1)//2 == d
    return n,j,m


def independent_templates(begins, ends, incoming):
    # Enumerate simple paths backwards. Each encountered cycle has an
    # independently insertable complete word at the earlier visit. Multiple
    # choices, or distinct cycles along a single complete path, are flagged.
    # Iterative Kosaraju, independent of the primary forward SCC routine.
    nodes=list(incoming)
    seen=set();order=[]
    for root in nodes:
        if root in seen:continue
        stack=[(root,False)]
        while stack:
            v,done=stack.pop()
            if done:order.append(v);continue
            if v in seen:continue
            seen.add(v);stack.append((v,True));stack.extend((w,False) for w in incoming[v] if w not in seen)
    reverse=defaultdict(list)
    for s in nodes:
        for t in incoming[s]:reverse[t].append(s)
    seen=set();components=[]
    for root in reversed(order):
        if root in seen:continue
        stack=[root];comp=set()
        while stack:
            s=stack.pop()
            if s in seen:continue
            seen.add(s);comp.add(s);stack.extend(reverse[s])
        components.append(comp)
    loops={}
    for component in components:
        if len(component)==1 and not any(s in incoming[s] for s in component):
            continue
        for s in component:
            internal=incoming[s]&component
            if len(internal)!=1:
                return None
            loops[s]=next(iter(internal))
    def paths(s,path,seen,insert):
        if s in loops and s not in seen and (insert is None or path[insert] not in component_of[s]):
            assert insert is None, 'two independent repetitions'
            insert=len(path)
        path=path+[s]
        if s in begins:
            digits=''.join(str(p[0]) for p in reversed(path))
            if insert is None:
                yield digits,None,None
            else:
                r=path[insert];cycle=[];h=r
                while True:
                    cycle.append(str(h[0]));h=loops[h]
                    if h==r:break
                split=len(path)-insert
                yield digits[:split],''.join(reversed(cycle)),digits[split:]
        for t in incoming[s]:
            if t not in seen and t!=s:
                yield from paths(t,path,seen|{s},insert)
    component_of={s:comp for comp in components for s in comp}
    return [(p,b,t) for s in ends for p,b,t in paths(s,[],set(),None)]


def all_k(p,b,tail,u,v):
    # Calculate scaled integral coefficients using only three literal
    # concatenations. Unlike the primary sieve, exact square classes are
    # calculated modulo small prime powers and with literal residue tables.
    m0=int(p+tail);m1=int(p+b+tail);m2=int(p+b+b+tail)
    Q=10**len(b)
    assert m2-m1==Q*(m1-m0)
    # Z(k)=(Q-1)^2 (8m(k)+1) = A*Q^k+B
    A=8*(m1-m0)*(Q-1)
    B=(8*m0+1)*(Q-1)**2-A
    assert A>0 and B
    def valuation(n,prime):
        e=0
        while n%prime==0:n//=prime;e+=1
        return e
    for prime,unit_precision in [(2,3),(5,1)]:
        cutoff=valuation(B,prime)+unit_precision
        unit=B//prime**valuation(B,prime)
        limit=prime**unit_precision
        qr={a*a%limit for a in range(limit) if a%prime}
        if valuation(B,prime)%2 or unit%limit not in qr:
            k=0;factor=A
            while factor%(prime**cutoff):
                k+=1;factor*=Q
            return [t for i in range(k) if (t:=index_pair(int(p+b*i+tail),u,v))]
    period=2520
    survivors=set(range(period))
    for prime in primerange(3,1001):
        if pow(Q,period,prime)!=1:continue
        vcommon=min(valuation(A,prime),valuation(B,prime))
        a, bb=A//prime**vcommon,B//prime**vcommon
        good={0} if vcommon%2 else {j*j%prime for j in range(prime)}
        survivors={k for k in survivors if (a*pow(Q,k,prime)+bb)%prime in good}
        if not survivors:return []
    raise RuntimeError('incomplete modular cover')


def raw_extinction(r, width, begins, ends, incoming):
    u,v=r.numerator,r.denominator;p=u*u;q=v*v;target=(p-q)//8
    for t in range(2*10**(width+1)):
        n=v*t+(v-1)//2;j=u*t+(u-1)//2
        m=n*(n+1)//2;d=j*(j+1)//2
        x=m%10;state=x,target
        if state not in ends:continue
        for _ in range(width):
            m//=10; y=m%10
            if abs(y-x)!=d%10:break
            old=[t for t in incoming[state] if t[0]==y]
            if not old:break
            assert len(old)==1
            state=old[0];d//=10;x=y
        else:return False
    return True


if __name__=='__main__':
    import sys
    base=json.load(open(sys.argv[1])); joint=json.load(open(sys.argv[2]))
    totals=Counter();sol=[];unresolved=[]
    for x,row in base.items():
        r=Fraction(x);u,v=r.numerator,r.denominator
        begins,ends,d=reversed_graph(u,v)
        if not d:assert row['status']=='empty';totals['empty']+=1;continue
        if row['status']=='finite':
            terms=independent_templates(begins,ends,d)
            assert terms is not None and all(b is None for _,b,_ in terms)
            assert len(terms)==row['words'] and max(len(w) for w,_,_ in terms)==row['max_digits']
            hits=sorted(t for w,_,_ in terms if (t:=index_pair(int(w),u,v)))
            assert hits==sorted(map(tuple,row['solutions']))
            totals['acyclic']+=1;sol.extend((x,*t) for t in hits);continue
        assert row['status']=='cyclic'
        z=joint[x]
        if z['extinct']:
            width=len(z['counts'])-1
            # Explicitly test every smaller centered line parameter by decimal D.
            for t in range(2*10**width):
                n=v*t+(v-1)//2;j=u*t+(u-1)//2;m=n*(n+1)//2
                if m>=10**width:break
                w=str(m)
                diff=int('0'+''.join(str(abs(int(a)-int(b))) for a,b in zip(w,w[1:])))
                assert diff!=j*(j+1)//2
            assert raw_extinction(r,width,begins,ends,d)
            totals['suffix-extinct']+=1;continue
        terms=independent_templates(begins,ends,d)
        if terms is None:unresolved.append(x);continue
        hits=set()
        for p,b,t in terms:
            if b is None:
                h=index_pair(int(p),u,v)
                if h:hits.add(h)
            else:hits.update(all_k(p,b,t,u,v))
        totals['single-cycle']+=1;sol.extend((x,*h) for h in sorted(hits))
    print('verified:',dict(totals),'open:',unresolved)
    print('all index pairs:',sol)
    assert list(totals.values()) and sum(totals.values())==993 and len(sol)==18 and len(unresolved)==10
