# Run the pinned old-spoke census with a companion extension before its subset search.
from pathlib import Path
from hashlib import sha256
p=Path(__file__).with_name('golden-fourteen-old-quadratic.py')
s=p.read_text();assert sha256(s.encode()).hexdigest()=='597124bf7b4a139fbad47f249d3b8c2fe2646cc2d871137fc3aa2877c96c58ae'
extra='''    # An exceptional axis carries precisely seven distinct spoke polynomials.
    ex=[]
    for (l0,l1,r),pairs in axes.items():
        if len(pairs)!=4:continue
        if l1!=Z:W=(Z,div(r,l1));U=(O,div(scale(l0,-1),l1))
        else:W=(div(r,l0),Z);U=(Z,O)
        aa=div(Q(U),den)
        polys=sorted({(div(Q(vs(W,v)),den),div(scale(B(vs(W,v),U),2),den)) for v in V})
        assert len(polys)==7
        assert max(Counter(b for c,b in polys).values())<=(1 if name=='A' else 2)
        ex.append((W,U,aa,polys))
    # In each field, every old-spoke palette has 6 or 7 labels, all of which must
    # occur among a no-old point's seven labels. Choose two with differing radical
    # coefficients: their two matched polynomials necessarily have distinct slopes.
    ms=Counter(); totalmixed=0; mixed_hist=Counter()
    for R,points in classes:
        groups={}
        for x,f in points.items():groups.setdefault(f,[]).append(x)
        ms['groups']+=len(groups)
        for f,anchors in groups.items():
            assert 6<=len(f)<=7
            v1,v2=next((r,s) for r,s in combinations(sorted(f),2) if r[1]!=s[1])
            candidates={}
            for W,U,aa,polys in ex:
                for i,(c,b) in enumerate(polys):
                    for j,(d,e) in enumerate(polys):
                        if b==e:continue
                        ms['maps']+=1
                        h=div(sub(sub(v1[0],v2[0]),sub(c,d)),sub(b,e));t=div(sub(v1[1],v2[1]),sub(b,e))
                        assert t!=Z
                        a0=mul(aa,add(sq(h),mul(R,sq(t))));a1=scale(mul(aa,mul(h,t)),2)
                        if (add(add(a0,mul(b,h)),c),add(a1,mul(b,t)))!=v1:continue
                        ms['first_polynomial']+=1
                        fresh=frozenset((add(add(a0,mul(B1,h)),C1),add(a1,mul(B1,t))) for C1,B1 in polys)
                        if len(fresh)!=7 or fresh&OLD or (Z,Z) in fresh or not f<=fresh:continue
                        y=(va(W,vm(U,h)),vm(U,t));assert frozenset(dx(y,emb(v),R) for v in V)==fresh
                        candidates[y]=fresh
            ms['palette_candidates']+=len(candidates)
            for y,palette in candidates.items():
                for x in anchors:
                    if dx(x,y,R) in palette|OLD:ms['compatible_pairs']+=1;totalmixed+=1
    print(json.dumps(dict(base=name,stage='mixed-old-no-old',stats=ms),sort_keys=True),flush=True)
    return
'''
marker='    # Count old-spoke quadratic / rational companion compatibility, including mutual distance.\n'
assert s.count(marker)==1
exec(compile(s.replace(marker,extra+marker),str(p),'exec'))
