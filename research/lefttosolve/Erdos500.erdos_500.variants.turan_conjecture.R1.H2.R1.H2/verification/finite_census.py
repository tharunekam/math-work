"""Exhaustive small-order checks for the restricted tetrahedron-removal project.

Run with a stock Python 3.10+ interpreter. The output contains aggregate counts
and small witnesses. It uses no random generator or external dependencies.
"""
import argparse
import hashlib
import itertools
import json
from collections import Counter
from math import comb
from pathlib import Path


def submasks(mask):
    value = mask
    while True:
        yield value
        if value == 0:
            return
        value = (value - 1) & mask


def freeze(counter):
    return {str(key): value for key, value in sorted(counter.items())}


class Space:
    def __init__(self, n):
        self.n = n
        self.vertices = tuple(range(n))
        self.triples = list(itertools.combinations(self.vertices, 3))
        self.bits = {e: 1 << i for i, e in enumerate(self.triples)}
        self.quads = list(itertools.combinations(self.vertices, 4))
        self.faces = {q: sum(self.bits[t] for t in itertools.combinations(q, 3)) for q in self.quads}
        self.full = (1 << len(self.triples)) - 1
        self.graphs = range(self.full + 1)
        self.counts = [tuple((g & f).bit_count() for f in self.faces.values()) for g in self.graphs]
        self.clean = [not (set(counts) & {1, 4}) for counts in self.counts]
        self.clean_masks = [g for g in self.graphs if self.clean[g]]

    def bit(self, vertices):
        return self.bits.get(tuple(sorted(vertices)), 0)

    def pulled(self, host, f):
        return sum(self.bits[t] for t in self.triples if host & self.bit(f[i] for i in t))


def graph_stats(s):
    distance, tetra_free_distance = Counter(), Counter()
    joint = Counter()
    for g, counts in enumerate(s.counts):
        d = min((g ^ clean).bit_count() for clean in s.clean_masks)
        distance[d] += 1
        assert (d == 0) == s.clean[g]
        if 4 not in counts:
            tetra_free_distance[d] += 1
            joint[counts.count(1), d] += 1
    return {"labelled": len(s.graphs), "clean": len(s.clean_masks),
            "tetrahedron_free": sum(tetra_free_distance.values()),
            "distance_to_nearest_clean": freeze(distance),
            "tetrahedron_free_distance": freeze(tetra_free_distance),
            "tetrahedron_free_singletons_vs_distance": [
                [b, d, v] for (b,d),v in sorted(joint.items())]}


def palette_stats(s):
    optional = Counter()
    palettes = completions = safe = clipping_cases = 0
    no_completion = fully_specified_only_failures = locally_extendible_failures = 0
    for high in s.graphs:
        for low in submasks(high):
            palettes += 1
            free = high ^ low
            allowed = [low | q for q in submasks(free)]
            completions += len(allowed)
            universal = all(s.clean[g] for g in allowed)
            exists = any(s.clean[g] for g in allowed)
            endpoint_test = all((high & f).bit_count() != 4 and
                                (high & f == 0 or (low & f).bit_count() >= 2)
                                for f in s.faces.values())
            assert universal == endpoint_test, (s.n, low, high)
            if not exists:
                no_completion += 1
                fixed_clean = all((low & f).bit_count() not in (1,4)
                                  for f in s.faces.values() if not free & f)
                local = all(any(c not in (1,4) for c in range((low & f).bit_count(), (high & f).bit_count()+1))
                            for f in s.faces.values())
                fully_specified_only_failures += fixed_clean
                locally_extendible_failures += local
            if not universal:
                continue
            safe += 1
            optional[free.bit_count()] += 1
            optional_triples = [set(t) for t,b in s.bits.items() if free & b]
            assert all(len(a & b) <= 1 for a,b in itertools.combinations(optional_triples,2))
            assert 3 * len(optional_triples) <= comb(s.n,2)
            for g in s.graphs:
                clipped = (g & high) | low
                forced = (low & ~g).bit_count() + (g & ~high).bit_count()
                assert clipped in allowed and s.clean[clipped]
                assert (g ^ clipped).bit_count() == forced == min((g ^ a).bit_count() for a in allowed)
                clipping_cases += 1
    return {"palettes": palettes, "completions_inspected": completions, "safe":safe,
            "safe_by_number_optional": freeze(optional), "clipping_optimality_inputs":clipping_cases,
            "without_any_clean_completion":no_completion,
            "no_completion_with_all_fully_specified_quads_clean": fully_specified_only_failures,
            "no_completion_with_every_quad_individually_extendible":locally_extendible_failures}


def pull_stats(s):
    classes = Counter()
    map_count=clean_host_cases=0
    four_faces=tuple(itertools.combinations(range(4),3))
    for f in itertools.product(s.vertices, repeat=4):
        image=tuple(sorted(set(f)))
        selected=[s.bit(f[j] for j in t) for t in four_faces]
        map_count+=1
        for g in s.graphs:
            c=sum(bool(g & b) for b in selected)
            assert c == (0 if len(image)<=2 else
                         int(bool(g & s.bits[image]))*2 if len(image)==3 else
                         (g & s.faces[image]).bit_count())
            if s.clean[g]:
                assert c not in (1,4)
                clean_host_cases+=1
            classes[len(image),c]+=1
    return {"maps_from_four":map_count,"map_graph_pairs":sum(classes.values()),
            "map_clean_graph_pairs":clean_host_cases,
            "pairs_by_number_distinct_images_and_induced_count":[[i,c,v] for (i,c),v in sorted(classes.items())]}


def clone_stats(s):
    cases=applicable=0
    for mask in range(1,1<<s.n):
        clean_vertices={i for i in s.vertices if mask>>i & 1}
        kept=sum(b for t,b in s.bits.items() if set(t)<=clean_vertices)
        quads=[j for j,q in enumerate(s.quads) if set(q)<=clean_vertices]
        for a in sorted(clean_vertices):
            f=tuple(i if i in clean_vertices else a for i in s.vertices)
            for g in s.graphs:
                h=s.pulled(g,f)
                assert ((h^g)&kept)==0
                assert (h^g).bit_count() <= (s.n-len(clean_vertices))*comb(s.n,2)
                cases+=1
                if all(s.counts[g][q] not in (1,4) for q in quads):
                    assert s.clean[h]
                    applicable+=1

    sparse_cases=0
    for g in s.graphs:
        bad=[q for j,q in enumerate(s.quads) if s.counts[g][j] in (1,4)]
        if len(bad)>=s.n:
            continue
        marks={min(q) for q in bad}
        C=set(s.vertices)-marks
        assert C and all(not set(q)<=C for q in bad)
        a=min(C)
        h=s.pulled(g,tuple(i if i in C else a for i in s.vertices))
        assert s.clean[h] and (h^g).bit_count()<=len(bad)*comb(s.n,2)
        sparse_cases+=1
    return {"graph_vertex_set_representative_triples":cases,"clean_domain_repairs":applicable,
            "repairs_by_one_mark_per_forbidden_quad":sparse_cases}


def link_stats(s):
    instances = clean_instances = witnesses = 0
    minority = boundary = quantitative = 0
    for g in s.graphs:
        tetra_free=4 not in s.counts[g]
        for v in s.vertices:
            matching_fours=0
            opposite=[q for q in s.quads if v not in q]
            for q in opposite:
                candidate=[t for t in itertools.combinations(q,3)]
                def link_count(t):
                    return sum(bool(g & s.bit((v,a,b))) for a,b in itertools.combinations(t,2))
                match=all(link_count(t)==1 for t in candidate)
                pairs=[set(p) for p in itertools.combinations(q,2) if g & s.bit((v,*p))]
                assert match == (len(pairs)==2 and pairs[0].isdisjoint(pairs[1]))
                if not match:
                    continue
                instances+=1
                matching_fours+=1
                if tetra_free:
                    bad=[t for t in candidate if not (g & s.bits[t]) and
                         (g & s.faces[tuple(sorted((v,*t)))]).bit_count()==1]
                    assert bad
                    witnesses+=len(bad)
                if s.clean[g]:
                    clean_instances+=1
                    raise AssertionError((s.n,g,v,q))
            if tetra_free:
                opposite_singletons=sum(1 for t in s.triples if v not in t and not g & s.bits[t]
                    and (g & s.faces[tuple(sorted((v,*t)))]).bit_count()==1)
                assert matching_fours<=opposite_singletons*max(0,s.n-4)
                quantitative+=1
        for a,b in itertools.combinations(s.vertices,2):
            rest=set(s.vertices)-{a,b}
            zero={x for x in rest if not g & s.bit((a,b,x))}
            one=rest-zero
            def charge(x,y):
                return (int(bool(g&s.bit((a,b,y)))) + int(bool(g&s.bit((a,x,y)))) +
                        int(bool(g&s.bit((b,x,y))))) != 2
            for am in submasks(sum(1<<x for x in zero)):
                A=tuple(x for x in zero if am>>x&1)
                for bm in submasks(sum(1<<x for x in one)):
                    B=tuple(x for x in one if bm>>x&1)
                    assert all(charge(x,y) or charge(y,x) for x in A for y in B)
                    r=max([0]+[sum(charge(x,y) for y in B) for x in A]+
                          [sum(charge(y,x) for x in A) for y in B])
                    assert min(len(A),len(B))<=2*r
                    minority+=1
                    boundary+=int(r>0 and min(len(A),len(B))==2*r)
    return {"induced_two_edge_matchings_in_links":instances,"tetra_free_missing_opposite_witness_choices":witnesses,
            "clean_link_induced_matchings":clean_instances,"quantitative_matching_link_cases":quantitative,
            "pair_minority_subset_cases":minority,
            "pair_minority_positive_equality_cases":boundary}

def sampling_stats(s):
    sample_checks = pair_checks = 0
    for t in range(4,s.n+1):
        subsets=list(map(set,itertools.combinations(s.vertices,t)))
        for B in range(1<<len(s.quads)):
            family=[set(q) for i,q in enumerate(s.quads) if B>>i & 1]
            bad=sum(any(q<=T for q in family) for T in subsets)
            assert bad <= len(family)*comb(s.n-4,t-4)
            assert bad*comb(s.n,4)<=len(family)*comb(t,4)*comb(s.n,t)
            sample_checks+=1
    for t in range(s.n+1):
        for pair in itertools.combinations(s.vertices,2):
            sets=itertools.combinations(s.vertices,t)
            containing=sum(set(pair)<=set(T) for T in sets)
            assert containing * comb(s.n,2) == comb(t,2)*comb(s.n,t)
            pair_checks+=1
    return {"bad_families_and_sample_sizes":sample_checks,"specified_pair_sample_identities":pair_checks}


def threshold_obstruction():
    s=Space(5)
    free=(0,1,2)
    lower={(0,1,4),(0,3,4),(1,3,4),(2,3,4)}
    low=sum(s.bits[t] for t in lower)
    high=low|s.bits[free]
    both=[tuple(c) for c in (s.counts[low],s.counts[high])]
    fixed=[q for q in s.quads if not set(free)<=set(q)]
    for q in fixed:
        i=s.quads.index(q)
        assert both[0][i]==both[1][i] and both[0][i] in (2,3)
    assert not s.clean[low] and not s.clean[high]
    assert all(any(c not in (1,4) for c in counts) for counts in zip(*both))
    return {"undetermined":free,"lower":sorted(lower),"quad_order":s.quads,
            "lower_quad_counts":both[0],"upper_quad_counts":both[1],
            "individual_quads_extendible":True,"clean_completions":0}


def abstract_charges():
    tight_examples=0
    tested=0
    for a,b in itertools.product(range(1,4), repeat=2):
        for shared in itertools.product(range(3),repeat=a*b):
            row=[sum(shared[i*b+j]!=1 for j in range(b)) for i in range(a)]
            col=[sum(shared[i*b+j]!=2 for i in range(a)) for j in range(b)]
            r=max(row+col)
            assert min(a,b)<=2*r
            tested+=1
            tight_examples+=r>0 and min(a,b)==2*r
    return {"bipartite_shared_count_tables_through_3_by_3":tested,
            "nonzero_sharp_minority_examples":tight_examples}


def block_counts():
    out=[]
    for k in range(9):
        n=4*k
        v=tuple(range(n))
        edges=[frozenset((4*i,4*i+1,4*i+2)) for i in range(k)]
        witnesses=[]
        for q in itertools.combinations(v,4):
            Q=frozenset(q)
            count=sum(e<=Q for e in edges)
            assert count<=1
            if count==1:witnesses.append(sum(1<<x for x in q))
        bad=len(witnesses)
        assert bad==k*(4*k-3)
        assert bad*(4*k-1)*(4*k-2)==6*comb(n,4)
        assert bad*k*k<=comb(n,4)
        marks=sum(1<<(4*i) for i in range(k))
        assert all(marks & q for q in witnesses)
        minimum=None
        if k<=3:
            minimum=min(mask.bit_count() for mask in range(1<<n) if all(mask&q for q in witnesses))
            assert minimum==k
        out.append({"k":k,"vertices":n,"one_edge_quads":bad,"edits_to_empty":len(edges),
                    "minimum_vertex_cover_brute_force":minimum})
    return out


def tight_pair_sample():
    """Two triples sharing a pair; rejected samples must contain an outside vertex."""
    out=[]
    for n in range(4,13):
        A={0,1,2};B={0,1,3}
        bad=[set(q) for q in itertools.combinations(range(n),4)
             if int(A<=set(q))+int(B<=set(q))==1]
        assert len(bad)==2*(n-4)
        histogram=[]
        for t in range(n+1):
            sampled=[set(q) for q in itertools.combinations(range(n),t)]
            rejected=sum(any(s<=T for s in bad) for T in sampled)
            by_parts=sum(comb(2,r)*comb(n-4,t-2-r) for r in (1,2) if 1<=t-2-r<=n-4)
            assert rejected==by_parts
            histogram.append(rejected)
        out.append({"n":n,"one_edge_quads":len(bad),"rejected_samples_by_t":histogram})
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    opts=parser.parse_args()
    report={"scope":"Labelled graphs on 0..5 vertices, all interval palettes, all maps from four vertices, all nonempty clean-set retractions. Finite checks only.",
            "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"n":{}}
    for n in range(6):
        s=Space(n)
        report["n"][str(n)]={"graphs":graph_stats(s),"palettes":palette_stats(s),"pulls":pull_stats(s),
                              "clones":clone_stats(s),"links":link_stats(s),"sampling":sampling_stats(s)}
    report["specified_five_vertex_obstruction"]=threshold_obstruction()
    report["abstract_pair_minority"]=abstract_charges()
    report["block_matchings"]=block_counts()
    report["two_triples_sharing_a_pair"]=tight_pair_sample()
    data=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    if opts.output:
        opts.output.write_bytes(data)
        print(f"{opts.output}: sha256={hashlib.sha256(data).hexdigest()}, bytes={len(data)}")
    else:
        print(data.decode(),end="")


if __name__=="__main__":
    main()

