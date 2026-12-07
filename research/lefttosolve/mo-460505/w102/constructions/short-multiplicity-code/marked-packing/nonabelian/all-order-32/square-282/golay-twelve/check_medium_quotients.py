"""Second two-pencil enumeration, using cosets of the compulsory direction and joint exact cover."""
import itertools
import json
from collections import Counter
from pathlib import Path

ROOT=Path(__file__).resolve().parent
points=list(itertools.product(range(3), repeat=3))
def code(x):return x[0]+3*x[1]+9*x[2]
def vec(x):return (x%3,x//3%3,x//9)
def sm(xs):return tuple(sum(t)%3 for t in zip(*xs))
def bits(s):return sum(1<<i for i in s)
def total(s):return sm([vec(x) for x in s])
def verify():
    doc=json.loads((ROOT/'two-medium-quotient.json').read_bytes())
    gl=[]
    for a,b,c in itertools.product([1,2],range(1,27),range(1,27)):
        m=tuple(code(tuple(sum(t)%3 for t in zip(*(tuple(i*u for u in vec(k)) for i,k in zip(vec(n),(a,b,c)))))) for n in range(27))
        if len(set(m))==27:gl.append(m)
    assert len(set(gl))==864
    total_seen=set();results=[]
    for case in doc['cases']:
        holes=set(case['holes']);hole_orbit={tuple(sorted(g[x] for x in holes)) for g in gl}
        assert len(hole_orbit)==case['orbit_size'] and not hole_orbit&total_seen
        total_seen|=hole_orbit
        T=set(range(27))-holes
        pairs=list(itertools.combinations(sorted(T),2));tri=list(itertools.combinations(sorted(T),3))
        mid=total(holes)
        P=[p for p in pairs if p[0]//3==p[1]//3]
        ab=tuple(sorted([code(((mid[0]+i)%3,mid[1],mid[2])) for i in [1,2]]));ok=False
        if ab in P:
            As=[bits(t) for t in tri if total(t)==(0,0,0) and not set(t)&set(ab)]
            Bs=[bits(t) for t in tri if total(t) in [(1,0,0),(2,0,0)] and not set(t)&set(ab)]
            for extra in itertools.combinations([p for p in P if not set(p)&set(ab)],3):
                if len({x for p in extra for x in p})!=6:continue
                if any(sum(vec(p[0])[j] for p in extra)%3 for j in (1,2)):continue
                edges=list(map(bits,extra));a_opts=[b for b in As if all((b&e).bit_count()<=1 for e in edges)]
                b_pts=bits(T-set(ab))^sum(edges);b_opts=[b for b in Bs if b&b_pts==b]
                # Each color partitions its own point set. Choose the scarcest still-uncovered
                # color/point pair, forbidding simultaneous two-point intersections cross-color.
                def solve(av,bv,ao,bo):
                    if not av and not bv:return True
                    choices=[]
                    for c,(cover,rows) in enumerate([(av,ao),(bv,bo)]):
                        for q in range(27):
                            if cover>>q&1:choices.append((c,[r for r in rows if r>>q&1]))
                    c,opts=min(choices,key=lambda s:len(s[1]))
                    for r in opts:
                        a2=[t for t in ao if (t&r).bit_count()<=c]
                        b2=[t for t in bo if (t&r).bit_count()<=1-c]
                        if solve(av^(0 if c else r),bv^(r if c else 0),a2,b2):return True
                    return False
                if solve(bits(T-set(ab)),b_pts,a_opts,b_opts):ok=True;break
        assert ok==bool(case['one_compatible_layout'])
        results.append([sorted(holes),len(hole_orbit),ok])
    assert len(total_seen)==2600 and sum(k for _,k,v in results if v)==1592
    return results
if __name__=='__main__':
    out=verify()
    print(json.dumps({'independent_hole_orbits':out,'accepted_hole_sets':sum(k for _,k,y in out if y)}))
