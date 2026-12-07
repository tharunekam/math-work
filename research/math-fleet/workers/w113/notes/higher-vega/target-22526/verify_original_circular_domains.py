"""Classify every Vega16 domain by actual maps, or an induced copy of a nine-site obstruction."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import argparse
import json
from verify_full_face_collar import read, indices, coloring_test, ORIGINAL_SHA, DELETION_SHA
from verify_practical_andrasfai_collars import check_edge_images, folded_fibres, fold

BASE = Path(__file__).resolve().parent


def induces_isomorphism(source, domain, host, order):
    sites = indices(domain)
    target = indices(order)
    def signature(rows, vertices, i):
        ns = [v for v in vertices if rows[i] >> v & 1]
        return (len(ns), tuple(sorted(sum(rows[v]>>j & 1 for j in vertices) for v in ns)))
    domain_tags = {v: signature(source,sites,v) for v in sites}
    host_tags = {v: signature(host,target,v) for v in target}
    if sorted(domain_tags.values()) != sorted(host_tags.values()):
        return None
    allowed = {i:[j for j in target if host_tags[j] == domain_tags[i]] for i in sites}
    occupied = {}
    def extend():
        if len(occupied) == len(sites):
            return [occupied[i] for i in sites]
        remaining = {
            v: [c for c in allowed[v] if c not in occupied.values() and all(
                ((source[v]>>u)&1) == ((host[c]>>j)&1) for u,j in occupied.items())]
            for v in sites if v not in occupied
        }
        v = min(remaining,key=lambda k: (len(remaining[k]),k))
        for c in remaining[v]:
            occupied[v] = c
            result = extend()
            if result is not None:
                return result
            del occupied[v]
        return None
    return extend()


def find_hom(source, mask, d):
    """Independent direct finite-domain graph CSP; cycle-position images are reduced by a rotation."""
    sites = indices(mask)
    n = 3*d-1
    P = [(x,y) for x in range(n) for y in range(n) if d <= (x-y)%n < 2*d]
    allowed = [sum(1<<y for x,y in P if x == v) for v in range(n)]
    domains = {v:(1<<n)-1 for v in sites}
    domains[max(sites,key=lambda v:(source[v]&mask).bit_count())] = 1
    def visit(todo):
        if not todo:
            return {}
        v = min(todo,key=lambda i: (todo[i].bit_count(),-(source[i]&mask).bit_count(),i))
        for c in range(n):
            if not (todo[v]>>c & 1):
                continue
            rest = {u:(p & allowed[c] if source[v]>>u&1 else p) for u,p in todo.items() if u != v}
            if all(rest.values()):
                ans = visit(rest)
                if ans is not None:
                    ans[v]=c
                    return ans
        return None
    return visit(domains)


def main(original, deletion):
    orig = read(original,ORIGINAL_SHA)
    selections = read(deletion,DELETION_SHA)
    A,H = orig['source_rows'],orig['host_Vega13_rows']
    raw = (BASE/'original-circular-domains.json').read_bytes()
    data = json.loads(raw)
    assert data['original_sha256'] == ORIGINAL_SHA
    old = {int(m):phi for m,phi in orig['maps_to_Andrasfai_F4'].items()}
    extra = {int(m):phi for m,phi in data['maximal_additional_A3_maps'].items()}
    minimal = data['minimal_obstructions']
    assert len(old)==10 and len(extra)==35 and len(minimal)==len(set(minimal))==92
    assert all(m.bit_count()==9 for m in minimal)
    edges=0
    for m,phi in [*old.items(),*extra.items()]:
        assert indices(m) == [i for i,v in enumerate(phi) if v>=0]
        d = 4 if m in old else 3
        edges += check_edge_images(A,phi,d)
        # All 45 certificates are realized at the given smallest index.
        assert find_hom(A,m,d-1) is None
        assert find_hom(A,m,d) is not None
        if m in extra:
            worst = 0
            for omitted in range(8):
                smaller = fold(phi,3,omitted)
                edges += check_edge_images(A,smaller,2)
                worst=max(worst,max(smaller.count(c)for c in range(5)))
            assert worst==4
    maximal = sorted([*old,*extra])
    assert all(not (a!=b and (a&b)==a) for a in maximal for b in maximal)
    allowed3={m for m in range(65536)if any((m&r)==m for r in extra)}
    allowed4={m for m in range(65536)if any((m&r)==m for r in old)}
    success=allowed3|allowed4
    forbidden={m for m in range(65536)if any((m&r)==r for r in minimal)}
    assert not(success&forbidden) and len(success|forbidden)==65536
    assert len(success)==63068 and len(forbidden)==2468
    iso={}
    shapes={2037:[],2041:[]}
    native_cases={}
    for m in sorted(minimal):
        matches=[(r,p) for r in shapes if (p:=induces_isomorphism(A,m,H,r)) is not None]
        assert len(matches)==1
        r,phi=matches[0];shapes[r].append(m);iso[str(m)]=[r,phi]
        native_cases[m]=coloring_test(m,A)
        assert native_cases[m][0]>0 and native_cases[m][1]==0
    # The two shapes suffice independently: each has ordinary but no acyclic cyclic 3-colouring.
    for r in shapes:
        ordinary,acyclic=coloring_test(r,H)
        assert ordinary>0 and acyclic==0
    # Verify that every nine-set with one of the two registered isomorphism types appears.
    candidates=set()
    spectrum={r:sorted((H[v]&r).bit_count() for v in indices(r))for r in shapes}
    for vertices in combinations(range(16),9):
        m=sum(1<<v for v in vertices);s=sorted((A[v]&m).bit_count()for v in vertices)
        if any(s==spectrum[r] and induces_isomorphism(A,m,H,r) is not None for r in shapes):
            candidates.add(m)
    assert candidates==set(minimal)
    # Native stronger full-F3 estimate beta <= (2-delta)^2/200 permits R3=R2/14.
    radii={}
    for K in (3,4):
        sigma=Q(3,100*K);r2=3*sigma*sigma/40;r3=r2/14;r4=r3/12
        assert (4-Q(1,8))/200*(r2-r3)>r3/4
        assert Q(6,5)*(4-Q(6,55))/200*(r3-r4)>r4/4
        radii[K]={'A2':str(r2),'A3':str(r3),'A4':str(r4)}
    deletion_examples={}
    for full,records in selections['targets'].items():
        cases={}
        for rec in records:
            m=rec['support']
            if m not in success:
                continue
            entries=[]
            for domain,phi in old.items():
                if m&domain != m:continue
                word=[c if m>>i&1 else -1 for i,c in enumerate(phi)]
                entries.append((folded_fibres(A,word)[0],domain))
            cases[str(rec['deleted'])]={'least_fibre_size_and_parent':min(entries) if entries else None,
                                        'maps_to_A3':find_hom(A,m,3) is not None}
        deletion_examples[full]=cases
    return {'original_sha256':ORIGINAL_SHA,'map_packet_sha256':sha256(raw).hexdigest(),
            'all_domains':65536,'Andrasfai_positive':len(success),'all_index_negative':len(forbidden),
            'maximal_A3_witnesses':len(extra),'maximal_A4_witnesses':len(old),
            'new_F3_ideal':len(allowed3),'previous_A4_ideal':len(allowed4),
            'additional_A3_domains':len(allowed3-allowed4),'old_A4_only':len(allowed4-allowed3),
            'maximal_domains':maximal,'cardinalities_of_maximal_domains':dict(Counter(m.bit_count()for m in maximal)),
            'original_images_checked':edges,'9_subsets_replayed':11440,'minimal_obstruction_types':
                {str(r):{'count':len(a),'original_Vega16_representative':min(a),'Vega13_edges':sum((H[v]&r).bit_count()for v in indices(r))//2}
                 for r,a in shapes.items()},
            'proper_fixed_first_colourings_of_obstructions':sum(y[0]for y in native_cases.values()),
            'acyclic_fixed_first_colourings_of_obstructions':sum(y[1]for y in native_cases.values()),
            'isomorphisms_to_physical_Vega13':iso,'physical_collar_radii':radii,
            'eleven_site_sections':deletion_examples}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
    p.add_argument('--deletions',type=Path,default=BASE/'Rigid-eleven-site-maps.json')
    args=p.parse_args()
    print(json.dumps(main(args.original,args.deletions),indent=2))
