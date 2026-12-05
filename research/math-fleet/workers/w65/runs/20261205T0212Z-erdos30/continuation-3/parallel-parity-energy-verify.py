import itertools, json, random


def tables(q, poly):
    v = q*q-1
    a = 1
    powers = []
    for _ in range(v):
        powers.append(a)
        a <<= 1
        if a & (v+1):
            a ^= poly
    assert a == 1 and len(set(powers)) == v
    d = [j for j in range(v) if powers[j] ^ powers[(q*j)%v] == 1]
    e = sorted(5*j%v for j in d)
    assert len(d) == len(e) == q
    def diff(a):
        tab = {}
        for i,j in itertools.permutations(range(q),2):
            r=(a[i]-a[j])%v
            assert r not in tab and r%(q+1)
            tab[r] = (i,j)
        assert len(tab)==q*(q-1)
        return tab
    dd, ee = diff(d), diff(e)
    assert dd.keys()==ee.keys()
    rows=[(*dd[r],*ee[r]) for r in sorted(dd) if 0<2*r<v]
    fibers=[[] for _ in range(v)]
    for i,j in itertools.product(range(q),repeat=2):
        fibers[(d[i]-e[j])%v].append((i,j))
    hist={k:sum(len(t)==k for t in fibers) for k in range(4)}
    assert sum(hist.values())==v
    assert hist[3]==(q-2)**2//6 and hist[2]==(3*q-4)//2 and hist[1]==q*q//2-q+2
    return rows,fibers,hist


def verify(f,g,rows,fibers):
    m=sum(f[i]==f[j] and g[k]==g[l] for i,j,k,l in rows)
    energy=sum(sum(f[i]*g[j] for i,j in t)**2 for t in fibers)
    assert 8*m==sum(f)**2+sum(g)**2-3*len(f)+energy
    assert 12*m >= len(f)**2-7*len(f)+4
    return m,energy


def exact(q,rows,fibers):
    signs=list(itertools.product((-1,1),repeat=q-1))
    signs=[(1,)+f for f in signs] # global sign flips preserve objective
    best=len(rows)+1; checked=0; witness=None
    for f in signs:
        for g in signs:
            m,energy=verify(f,g,rows,fibers)
            checked+=1
            if m<best:
                best=m; witness=(f,g,energy)
    return {'assignments_mod_sign':checked,'exact_min':best,'witness':witness}


def greedy(q,rows,fibers,seed=650033,restarts=64):
    rng=random.Random(seed)
    inc=[[[] for _ in range(q)] for _ in range(2)]
    for n,(i,j,k,l) in enumerate(rows):
        inc[0][i].append(n);inc[0][j].append(n)
        inc[1][k].append(n);inc[1][l].append(n)
    best=len(rows)+1; witness=None
    for trial in range(restarts):
        f=[rng.choice((-1,1)) for _ in range(q)]
        g=[rng.choice((-1,1)) for _ in range(q)]
        current,_=verify(f,g,rows,fibers)
        while True:
            choices=[]; delta=0
            for side,sign in enumerate((f,g)):
                for a in range(q):
                    change=0
                    for n in inc[side][a]:
                        i,j,k,l=rows[n]
                        if side==0 and g[k]==g[l]:
                            change += -1 if f[i]==f[j] else 1
                        elif side==1 and f[i]==f[j]:
                            change += -1 if g[k]==g[l] else 1
                    if change<delta:
                        choices=[(side,a)];delta=change
                    elif change==delta and delta<0:
                        choices.append((side,a))
            if not choices: break
            side,a=rng.choice(choices)
            (f,g)[side][a]*=-1
            current+=delta
        m,energy=verify(f,g,rows,fibers)
        assert current==m
        if m<best:
            best=m;witness=(f,g,energy)
    return {'seed':seed,'restarts':restarts,'attained_min_upper_bound':best,'witness':witness}


if __name__=='__main__':
    out=[]
    for q,poly in [(8,0x43),(32,0x409),(128,0x402b)]:
        rows,fibers,hist=tables(q,poly)
        result=exact(q,rows,fibers) if q==8 else greedy(q,rows,fibers)
        out.append({'q':q,'poly':hex(poly),'hist':hist,'lower_bound':max(0,(q*q-7*q+4+11)//12),'result':result})
    print(json.dumps(out,separators=(',',':')))
