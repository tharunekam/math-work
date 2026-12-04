"""Independently reconstruct signed physical types, four-face relations and terminal tests."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DG = ROOT / 'dense-geometry'
FC = DG / 'four-components'
SYMBOLS = tuple(range(-6, 7))
ZERO = (0,) * 6
BASIS = (
    (0,0,1,2,1,0), (0,0,1,-2,0,-1), (1,0,0,2,1,0), (1,0,0,-2,0,-1),
    (0,0,2,1,0,0), (0,0,2,-1,0,0), (0,1,2,0,0,0), (0,1,-2,0,0,0),
    (1,0,2,0,0,0), (0,0,0,0,1,0), (0,0,0,0,0,1),
)
EDGES = tuple(combinations(range(4), 2))
FACES = [[EDGES.index((i,j)),EDGES.index((j,k)),EDGES.index((i,k))]
         for opposite in range(4)
         for i,j,k in [tuple(v for v in range(4) if v != opposite)]]
LITERAL_ZERO = (0,0,0,2,0,0)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * row[0] * determinant([list(r[1:]) for j,r in enumerate(rows) if i != j])
               for i,row in enumerate(rows) if row[0])


def terminal_tables():
    hist = {'one_pure_source': [], 'single_cross': []}
    data = []
    for leaf,h in product(range(4),range(2)):
        bit = [int(i == leaf) for i in range(4)]
        cols = [(0,1,2,bit[0]+bit[1]),(0,1,-2,-bit[2]-bit[3]),
                (1,0,2,bit[0]+bit[2]),(1,0,-2,-bit[1]-bit[3]),(0,2,1,h),(0,-2,1,h)]
        for param in (-1,0,1):
            test = [(a,0,p,j,d) for a,p,j,d in cols] + [(0,1,2,0,0),(0,1,-2,0,0),
                                                       (0,0,0,0,1),(1,0,0,0,param)]
            hit = any(abs(determinant(c)) == 1 for c in combinations(test,5))
            data.append(dict(kind='one_pure_source',isolated=leaf,h=h,u=param,unit=hit))
            if not hit:
                hist['one_pure_source'].append([leaf,h,param])
        for sign in (-1,1):
            test = cols + [(1,2*sign,0,0),(0,0,0,1)]
            hit = any(abs(determinant(c)) == 1 for c in combinations(test,4))
            data.append(dict(kind='single_cross',isolated=leaf,h=h,cross=sign,unit=hit))
            if not hit:
                hist['single_cross'].append([leaf,h,sign])
    return data,hist


def label(sym):
    return min(abs(sym),4)


def signed_unit(sym):
    return (sym>0)-(sym<0)


def normalize(v):
    sign = next((signed_unit(n) for n in v if n),1)
    return tuple(sign*n for n in v),sign


def face_type(q):
    groups = Counter(label(x) for x in q if x)
    if sum(groups.values()) == 1 or len(groups)>2 or sorted(groups.values()) == [1,1]:
        return None
    if sum(groups.values()) == 3:
        if len(groups)==1 and next(iter(groups)) in (3,4):
            return None
        if len(groups)==2:
            target = next(i for i in groups if groups[i]==2)
            source = next(i for i in groups if groups[i]==1)
            if source in (3,4):
                if target not in (3,4) or len({signed_unit(x) for x in q if label(x)==target})>1:
                    return None
    v = tuple(sum(signed_unit(x) for x in q if label(x)==i) for i in range(1,5))
    return normalize(v + tuple(sum(signed_unit(x) for x in q if abs(x)==s) for s in (5,6)))


def cluster_test(faces):
    groups = [{i} for i in range(6)]
    def merge(nodes):
        touched = [g for g in groups if g.intersection(nodes)]
        for g in touched:
            groups.remove(g)
        groups.append(set(nodes).union(*touched))
    cross_cut_nodes = set()
    ordinary = []
    for ids,q in zip(FACES,faces):
        live = [(i,x) for i,x in zip(ids,q) if x]
        part = defaultdict(list)
        for i,x in live:
            part[label(x)].append((i,x))
        if len(live)==2:
            (i,x),(j,y) = live
            ordinary.append((i,j,signed_unit(x)==signed_unit(y)))
            if label(x)==4 and abs(x)!=abs(y):
                cross_cut_nodes.update((i,j))
        if len(live)!=3:
            continue
        if len(part)==1:
            t=next(iter(part))
            if t!=1:
                continue
        else:
            t=next(k for k in part if len(part[k])==2)
            s=next(k for k in part if len(part[k])==1)
            if s not in (3,4) and (s,t) not in {(1,3),(2,4),(1,2)}:
                continue
        if len({signed_unit(x) for _,x in part[t]})>1:
            return False
        merge([i for i,_ in part[t]])
    if cross_cut_nodes:
        merge(cross_cut_nodes)
    color = {i:j for j,g in enumerate(groups) for i in g}
    between = defaultdict(list)
    for i,j,bad in ordinary:
        if color[i]==color[j] and bad:
            return False
        between[tuple(sorted((color[i],color[j])))].append(bad)
    return all(len(v)==1 or not any(v) for v in between.values())


def functional(t):
    a,b,p,j,l,r=t
    if t in ((0,0,0,2,2,0),(0,0,0,2,0,2)):
        return 1
    if (a,p) in ((1,0),(0,1)) and abs(j)==2:
        return j//2
    return 0


def physical_geometry(edges,faces):
    # The two mixed faces share only their a edge, and each ordinary face joins
    # one j edge of each mixed face. Edge counts test distinctness of all nodes.
    assert sorted(map(abs,edges))==[0,1,4,4,4,4]
    exterior = next(i for i,x in enumerate(edges) if abs(x)==1)
    zero=edges.index(0)
    assert not set(EDGES[exterior]).intersection(EDGES[zero])
    pairs = []
    ordinary = []
    for indices,q in zip(FACES,faces):
        j = {i for i in indices if abs(edges[i])==4}
        assert len(j)==2
        assert abs(sum(signed_unit(x) for x in q if abs(x)==4))==2
        (pairs if exterior in indices else ordinary).append(j)
    assert len(pairs)==len(ordinary)==2 and pairs[0].isdisjoint(pairs[1])
    assert all(len(g & e)==1 for g in pairs for e in ordinary)


def main():
    all_faces={q:face_type(q) for q in product(SYMBOLS,repeat=3)}
    pretypes={v for t in all_faces.values() if t for v in [t[0]]} - {ZERO}
    minors = tuple(combinations(BASIS,5))
    kept=sorted(v for v in pretypes if all(abs(determinant(m+(v,)))!=1 for m in minors))
    ids={v:i+1 for i,v in enumerate(kept)}
    ok={q:(None if t is None else (0 if t[0]==ZERO else t[1]*ids[t[0]] if t[0] in ids else None))
        for q,t in all_faces.items()}
    cochain=list(map(functional,kept))
    counts=Counter()
    cache=defaultdict(set)
    lifted=Counter()
    # Join the four oriented triangle restrictions along shared *physical* edges.
    # The opposite-3 triangle fixes three symbols first. Matching candidate fourth
    # vertex labels in the other three triangles avoids visiting rejected tuples.
    left=defaultdict(list)
    for u,v in product(SYMBOLS,repeat=2):
        left[u,v]=[z for z in SYMBOLS if ok[(u,z,-v)] is not None]
    for (ab,bc,negac),id3 in ok.items():
        if id3 is None:
            continue
        ac=-negac
        for ad in SYMBOLS:
            for bd in left[ab,ad]:
                for cd in set(left[ac,ad]).intersection(left[bc,bd]):
                    edges=(ab,ac,ad,bc,bd,cd)
                    faces=[(edges[u],edges[v],-edges[w]) for u,v,w in FACES]
                    counts['all_faces_allowed']+=1
                    if not cluster_test(faces):
                        continue
                    counts['passing_clusters']+=1
                    rel=[0]*len(kept)
                    mask=0
                    for opposite,q in enumerate(faces):
                        col=ok[q]
                        if col:
                            k=abs(col)-1
                            rel[k] += (-1)**opposite*signed_unit(col)
                            mask |= 1<<k
                    if not any(rel):
                        continue
                    counts['nonzero_relation_assignments']+=1
                    r,_=normalize(rel)
                    cache[r].add(mask)
                    if sum(s*t for s,t in zip(r,cochain))==0:
                        continue
                    support={v for v,n in zip(kept,r) if n}
                    assert sum(map(abs,r))==4 and mask==sum(1<<(ids[v]-1) for v in support)
                    if LITERAL_ZERO in support:
                        physical_geometry(edges,faces)
                        lifted['two_central_ordinary_faces']+=1
                    else:
                        assert {(0,1,0,2,0,0),(0,1,0,-2,0,0)}.issubset(support)
                        lifted['both_crossed_b_gains']+=1
    dataset=json.loads((FC/'crossed_cut_certificate.json').read_text())
    assert list(map(list,kept))==dataset['types']
    assert cochain==dataset['functional'] and counts==dataset['counts']
    assert cache=={tuple(t['relation']):set(t['face_masks']) for t in dataset['relation_and_face_mask_cache']}
    bad=sorted(r for r in cache if sum(s*t for s,t in zip(r,cochain)))
    assert list(map(list,bad))==dataset['nonzero_syndromes']
    assert all(all(sum(t[k]*n for t,n in zip(kept,r))==0 for k in range(6)) for r in cache)
    zero_rows=(BASIS[4],BASIS[5],BASIS[6],BASIS[8],BASIS[9],BASIS[10])
    assert abs(determinant(zero_rows))==4 and not any(map(functional,zero_rows)) and functional(BASIS[0])==1
    tests,hist=terminal_tables()
    assert sorted(tests,key=str)==sorted(dataset['terminal_minor_tables'],key=str)
    inputs=[FC/'FOUR-COMPONENTS-WITHOUT-RAINBOW.md',FC/'crossed_cut_certificate.py',
            FC/'crossed_cut_certificate.json',FC/'SEPARATE-EXTERIOR-COMPLETION.md',FC/'SEPARATE-EXTERIOR-SOURCES.md',
            DG/'COMMON-EXTERIOR-CYCLE.md',DG/'THREE-COMPONENTS-WITHOUT-RAINBOW.md',
            DG/'INCOMING-CYCLE-EXCHANGES.md',DG/'SIMPLE-CYCLE-SINK.md',DG/'TWO-EDGE-COMPONENTS.md',
            DG/'THREE-EDGE-COMPONENTS.md',DG/'NO-THREE-LABEL-TRIANGLES.md',ROOT/'four-component-independent-review'/'SHA256SUMS',
            ROOT/'three-component-review'/'SHA256SUMS']
    return dict(inputs={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in inputs},
                terminal_nonunits=hist,triangle_types_before_minor_test=len(pretypes),
                retained_types=len(kept),determinants_per_type=len(minors),
                edge_assignments=13**6,counts=counts,normalized_relations=len(cache),
                all_relation_face_masks_equal_to_author=True,nonzero_syndrome_count=len(bad),
                nonzero_syndromes=[[[list(t),n] for t,n in zip(kept,r) if n] for r in bad],
                nonzero_syndrome_physical_lifts=lifted,zero_functional_basis_det=determinant(zero_rows))


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
