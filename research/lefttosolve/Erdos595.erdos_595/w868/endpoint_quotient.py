"""Decide finite triangle realization in a simple K4-free graph.

Input JSON: {"n": number of labels, "triples": [[a,b,c], ...]}.
Run with --verify CERT to verify a positive result or --self-test to compare
two independent finite search algorithms, including all five-label systems.
"""

import argparse
import itertools
import json
import sys
from pathlib import Path


def normalize(n, triples):
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    result = set()
    for t in triples:
        if (not isinstance(t, (tuple, list)) or len(t) != 3
                or any(type(x) is not int or not 0 <= x < n for x in t)):
            raise ValueError("expected triples of label indices between 0 and n-1")
        result.add(tuple(sorted(t)))
    return sorted(result)


def contains_four(edges):
    neighbors = {}
    for x, y in edges:
        neighbors.setdefault(x, set()).add(y)
        neighbors.setdefault(y, set()).add(x)
    for x, y in edges:
        common = neighbors[x] & neighbors[y]
        if any(v in neighbors[u] for u, v in itertools.combinations(common, 2)):
            return True
    return False


def root(parent, x):
    while parent[x] != x:
        x = parent[x]
    return x


def glue(parent, triple, bits):
    child = parent.copy()
    starts = [2 * a + b for a, b in zip(triple, bits)]
    for i in range(3):
        end = starts[i] ^ 1
        following = starts[(i + 1) % 3]
        a, b = root(child, end), root(child, following)
        child[b] = a
    return child


def edge_images(parent):
    names = {}
    vertices = []
    for i in range(len(parent)):
        r = root(parent, i)
        vertices.append(names.setdefault(r, len(names)))
    return [vertices[i:i + 2] for i in range(0, len(vertices), 2)]


def bad_quotient(images):
    return any(x == y for x, y in images) or contains_four(images)


def solve(n, triples):
    triples = normalize(n, triples)
    if any(len(set(t)) != 3 for t in triples):
        return {"realizable": False, "reason": "repeated label in a triple", "nodes": 0}
    # The two ports of each label are interchangeable until its first use.
    # Fix that first occurrence to bit zero to quotient these independent flips.
    seen = set()
    options = []
    for triple in triples:
        options.append(list(itertools.product(*((0, 1) if x in seen else (0,) for x in triple))))
        seen.update(triple)
    nodes = 0

    def visit(i, parent, choices):
        nonlocal nodes
        nodes += 1
        images = edge_images(parent)
        if bad_quotient(images):
            return None
        if i == len(triples):
            return {"bits": choices, "edges": images}
        for bits in options[i]:
            witness = visit(i + 1, glue(parent, triples[i], bits), choices + [list(bits)])
            if witness is not None:
                return witness
        return None

    witness = visit(0, list(range(2 * n)), [])
    return {"realizable": witness is not None, "nodes": nodes, **(witness or {})}


def forms_triangle(edges):
    edges = [frozenset(e) for e in edges]
    return len(set(edges)) == 3 and len(set.union(set(), *edges)) == 3


def verify(n, triples, certificate):
    """Independently check the displayed host, then recompute the exact quotient."""
    triples = normalize(n, triples)
    if not isinstance(certificate, dict):
        return False
    edges = certificate.get("edges")
    bits = certificate.get("bits")
    if (certificate.get("realizable") is not True
            or not isinstance(edges, list) or len(edges) != n
            or not isinstance(bits, list) or len(bits) != len(triples)):
        return False
    if any(not isinstance(e, list) or len(e) != 2
           or any(type(x) is not int or not 0 <= x < 2 * n for x in e)
           or e[0] == e[1] for e in edges):
        return False
    # Directly check all possible four-vertex subsets of the explicit graph.
    graph = {frozenset(e) for e in edges}
    verts = {v for edge in graph for v in edge}
    if any(all(frozenset(e) in graph for e in itertools.combinations(q, 2))
           for q in itertools.combinations(verts, 4)):
        return False
    if not all(forms_triangle([edges[a] for a in t]) for t in triples):
        return False
    parent = list(range(2 * n))
    for t, b in zip(triples, bits):
        if not isinstance(b, list) or len(b) != 3 or any(type(x) is not int or x not in (0, 1) for x in b):
            return False
        parent = glue(parent, t, b)
    return edges == edge_images(parent)


def direct_oracle(n, triples):
    """Assign edges directly up to vertex renaming, independently of quotient bits."""
    triples = normalize(n, triples)
    if any(len(set(t)) != 3 for t in triples):
        return False
    order = sorted(range(n), key=lambda a: -sum(a in t for t in triples))
    assigned = {}

    def visit(i, used):
        if i == n:
            return True
        a = order[i]
        # Two old endpoints, one new endpoint, or two new endpoints.
        choices = itertools.chain(itertools.combinations(range(used), 2),
                                  ((x, used) for x in range(used)), [(used, used + 1)])
        for e in choices:
            assigned[a] = e
            valid = True
            for t in triples:
                if a not in t:
                    continue
                known = [assigned[v] for v in t if v in assigned]
                if len(known) == 2 and len(set(known[0]) & set(known[1])) != 1:
                    valid = False
                    break
                if len(known) == 3 and not forms_triangle(known):
                    valid = False
                    break
            graph = {frozenset(edge) for edge in assigned.values()}
            if valid:
                # This oracle checks a clique via its six direct edge memberships.
                vertices = range(max(used, max(e) + 1))
                valid = not any(all(frozenset(p) in graph for p in itertools.combinations(q, 2))
                                for q in itertools.combinations(vertices, 4))
            if valid and visit(i + 1, max(used, max(e) + 1)):
                return True
            del assigned[a]
        return False

    return visit(0, 0)


def self_test():
    counts = {}
    for n in range(6):
        possible = list(itertools.combinations(range(n), 3))
        yes = 0
        for mask in range(1 << len(possible)):
            ts = [t for j, t in enumerate(possible) if mask & (1 << j)]
            cert = solve(n, ts)
            assert cert["realizable"] == direct_oracle(n, ts), (n, ts)
            if cert["realizable"]:
                assert verify(n, ts, cert), (n, ts)
                yes += 1
        counts[n] = {"realizable": yes, "total": 1 << len(possible)}
    wheel = lambda k: [(0, 1 + j, 1 + (j + 1) % k) for j in range(k)]
    fano = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
    k5_edges = list(itertools.combinations(range(5), 2))
    k5_triangles = [tuple(k5_edges.index(e) for e in itertools.combinations(t, 2))
                    for t in itertools.combinations(range(5), 3)]
    examples = [
        ("odd-wheel-5", 6, wheel(5), False),
        ("even-wheel-6", 7, wheel(6), True),
        ("Fano plane", 7, fano, False),
        ("K5 triangles realizable only with a four-clique", 10, k5_triangles, False),
        ("two triangles force coincident edges", 4, [(0, 1, 2), (0, 1, 3)], True),
        ("tetrahedron boundary folded to a triangle", 6,
         [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)], True),
        ("repeated label", 2, [(0, 0, 1)], False),
    ]
    result = {}
    for name, n, ts, expected in examples:
        cert = solve(n, ts)
        assert cert["realizable"] == direct_oracle(n, ts) == expected, name
        relabeled = [tuple(n - 1 - v for v in reversed(t)) for t in reversed(ts)]
        assert solve(n, relabeled)["realizable"] == direct_oracle(n, relabeled) == expected
        if expected:
            assert verify(n, ts, cert)
            altered = {**cert, "edges": [[0, 0], *cert["edges"][1:]]}
            assert not verify(n, ts, altered)
        if name == "two triangles force coincident edges":
            assert set(cert["edges"][2]) == set(cert["edges"][3])
        result[name] = cert
    return {"exhaustive_by_label_count": counts, "examples": result}


def has_odd_link(n, triples):
    for center in range(n):
        neighbors = [set() for _ in range(n)]
        for t in triples:
            if center in t:
                x, y = [v for v in t if v != center]
                neighbors[x].add(y)
                neighbors[y].add(x)
        colors = {}
        for start in range(n):
            if start in colors:
                continue
            colors[start] = False
            pending = [start]
            while pending:
                v = pending.pop()
                for w in neighbors[v]:
                    if w not in colors:
                        colors[w] = not colors[v]
                        pending.append(w)
                    elif colors[v] == colors[w]:
                        return True
    return False


def classify_six():
    n = 6
    possible = list(itertools.combinations(range(n), 3))
    index = {t: i for i, t in enumerate(possible)}
    # Each relabeling permutes the twenty bit positions of a labeled system.
    transforms = [[1 << index[tuple(sorted(p[x] for x in t))] for t in possible]
                  for p in itertools.permutations(range(n))]
    seen = bytearray(1 << len(possible))
    categories = {}
    exceptions = []
    all_positives_fit_triangle = True
    for mask in range(len(seen)):
        if seen[mask]:
            continue
        inds = [i for i in range(len(possible)) if mask & (1 << i)]
        orbit = {sum(transform[i] for i in inds) for transform in transforms}
        assert not any(seen[m] for m in orbit)
        for image in orbit:
            seen[image] = 1
        ts = [possible[i] for i in inds]
        quotient = solve(n, ts)
        positive = quotient["realizable"]
        assert positive == direct_oracle(n, ts), ts
        shadow_edges = {e for t in ts for e in itertools.combinations(t, 2)}
        if contains_four(shadow_edges):
            category = "four-clique shadow"
            assert not positive
        elif has_odd_link(n, ts):
            category = "odd link without four-clique shadow"
            assert not positive
            exceptions.append(ts)
        elif positive:
            category = "realizable"
            assert verify(n, ts, quotient)
            fits = any(all(len({c[i] for i in t}) == 3 for t in ts)
                       for c in itertools.product(range(3), repeat=n))
            all_positives_fit_triangle &= fits
        else:
            category = "other obstruction"
        counts = categories.setdefault(category, {"classes": 0, "labeled": 0})
        counts["classes"] += 1
        counts["labeled"] += len(orbit)
    assert sum(seen) == 2 ** 20
    return {"categories": categories,
            "all_positive_classes_realize_in_a_single_triangle": all_positives_fit_triangle,
            "odd_link_representatives_without_four_clique_shadow": exceptions}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", nargs="?")
    parser.add_argument("--verify", metavar="CERT")
    parser.add_argument("--oracle", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--classify-six", action="store_true",
                        help="classify every six-label system up to relabeling with both solvers")
    args = parser.parse_args()
    if args.self_test:
        result = self_test()
    elif args.classify_six:
        result = classify_six()
    else:
        instance = json.loads(Path(args.instance).read_text() if args.instance else sys.stdin.read())
        n, ts = instance["n"], instance["triples"]
        if args.verify:
            correct = verify(n, ts, json.loads(Path(args.verify).read_text()))
            print(json.dumps({"valid": correct}))
            return 0 if correct else 1
        result = solve(n, ts)
        if args.oracle:
            result["oracle"] = direct_oracle(n, ts)
            assert result["oracle"] == result["realizable"]
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
