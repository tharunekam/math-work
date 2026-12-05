"""Independent exact replay of the binary-six / ternary-eight circuit window."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from functools import reduce

def boundary(t):
    bits = [1 << i for i in range(10) if t & (1 << i)]
    return {t ^ b: (-1)**j for j,b in enumerate(bits)}

def inverse(A):
    a = [[Fraction(v) for v in row] + [Fraction(i==j) for j in range(8)]
         for i,row in enumerate(A)]
    for j in range(8):
        k = next(i for i in range(j,8) if a[i][j])
        a[k],a[j] = a[j],a[k]
        pivot = a[j][j]
        a[j] = [v/pivot for v in a[j]]
        for i in range(8):
            if i != j:
                q = a[i][j]
                a[i] = [x-q*y for x,y in zip(a[i],a[j])]
    return [x[8:] for x in a]

def rational_rank(rows):
    basis = {}
    for v in rows:
        v = list(v)
        for i in range(12):
            if v[i] == 0:
                continue
            if i not in basis:
                basis[i] = v
                break
            b = basis[i]
            p,q = b[i],v[i]
            v = [p*x-q*y for x,y in zip(v,b)]
            d = reduce(gcd,v,0)
            if d:
                v = [x//d for x in v]
    return len(basis)

def run(r,t,core,variant):
    R = [x|core for x in r]
    T = [x|core for x in t]
    degree = T[0].bit_count()
    board = [sum(1<<i for i in s) for s in combinations(range(10),degree)]
    cols = {x:boundary(x) for x in board}
    inv = inverse([[cols[x].get(y,0) for x in T] for y in R])
    visible, hidden = [], []
    for x in board:
        if x in T:
            continue
        g = tuple(-3*sum(c*cols[x].get(y,0) for c,y in zip(w,R)) for w in inv)
        assert all(a.denominator==1 and abs(a)<=3 for a in g)
        g = tuple(map(int,g))
        (visible if any(g) else hidden).append((x,g))
    # Pack eight signed Cramer coordinates into one Python integer with byte digits.
    # Four summands have absolute value <=12 in each digit. Adding 16 per digit
    # permits exact coordinate extraction without cross-digit carry or borrow.
    def enc(g):return sum(z<<(8*i) for i,z in enumerate(g))
    offset=sum(16<<(8*i) for i in range(8))
    vs=[(x,enc(g)) for x,g in visible]
    weights=wide=0
    hist={}
    for k in (3,4):
        for group in combinations(vs,k):
            for ss in product([1,-1],repeat=k-1):
                signs=(1,)+ss
                step=offset+sum(s*g for s,(_,g) in zip(signs,group))
                values=step.to_bytes(8,'little')
                if sum(i in (11,21) for i in values)!=1 or sum(i in (9,23) for i in values)!=1:
                    continue
                if any(i not in (8,9,11,12,14,18,20,21,23,24) for i in values):
                    continue
                c=[i-16 for i in values]
                base=[x for x,_ in group]
                extras=((None,0),) if k==4 else ((x,sign) for x,_ in hidden for sign in (1,-1))
                for hidden_x,hidden_s in extras:
                    weights+=1
                    F=T+base+([] if hidden_x is None else [hidden_x])
                    C=c+[3*i for i in signs]+([] if hidden_x is None else [3*hidden_s])
                    if (reduce(int.__or__,F)^reduce(int.__and__,F))!=1023:
                        continue
                    wide+=1
                    incidence={z:[cols[x].get(z,0) for x in F] for x in F for z in cols[x]}
                    eligible=[v for v in incidence.values() if sum(x*y for x,y in zip(C,v))==0]
                    assert all(sum(x*y for x,y in zip(C,incidence[y]))==0 for y in R)
                    rr=rational_rank(eligible)
                    hist[rr]=hist.get(rr,0)+1
    print(variant, core, len(visible),len(hidden),8*(comb(len(visible),4)+comb(len(visible),3)*len(hidden)),weights,wide,hist,flush=True)

r=[41,49,52,74,82,84,100,104]
t=[116,53,57,86,90,105,106,108]
for variant in range(2):
    for pad in range(4):
        run(r,t,((1<<pad)-1)<<7,variant)
    r,t=[127^x for x in t],[127^x for x in r]
