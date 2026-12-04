#!/usr/bin/env python3
"""Bounded exact search for C4-free regular |G|-fold covers of K_|G|.

All root-star voltages are normalized to identity.  A distinguished core
row has distinct entries, so relabeling its other core vertices sorts it.
Every binomial(q,2) subset is tried: a uniform shift is NOT a symmetry.
Results are computational evidence, not Lean-certified proofs.
"""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import time


def group(name, q):
    if name == "cyclic":
        labels = list(range(q))
        table = [[(i + j) % q for j in labels] for i in labels]
    elif name == "elementary2":
        assert q > 0 and q & (q - 1) == 0
        labels = list(range(q))
        table = [[i ^ j for j in labels] for i in labels]
    elif name == "s3":
        assert q == 6
        labels = list(itertools.permutations(range(3)))
        index = {g: i for i, g in enumerate(labels)}
        table = [[index[tuple(g[h[k]] for k in range(3))]
                  for h in labels] for g in labels]
    else:
        raise ValueError(name)
    inv = [next(j for j in range(q)
                if table[i][j] == table[j][i] == 0) for i in range(q)]
    return labels, table, inv


def validate(a, table, inv):
    q = len(a)
    assert all(a[j][i] == inv[a[i][j]]
               for i in range(q) for j in range(q) if i != j)
    neighbors = [set() for _ in range(q * q)]
    for i in range(q):
        for x in range(q):
            for j in range(q):
                if i != j:
                    neighbors[i * q + x].add(j * q + table[x][a[i][j]])
    assert all(v in neighbors[w] for v, ns in enumerate(neighbors) for w in ns)
    max_codegree = max((len(neighbors[i] & neighbors[j])
                       for i in range(q * q) for j in range(i)), default=0)
    triangle_incidence = [sum(w in neighbors[u] for u, w in
                             itertools.combinations(sorted(ns), 2))
                          for ns in neighbors]
    triangles = sum(triangle_incidence) // 3
    assert max_codegree <= 1
    assert all(len(ns) == q - 1 for ns in neighbors)
    return {"vertices": q * q, "edges": q * q * (q - 1) // 2,
            "degree": q - 1, "maximum_codegree": max_codegree,
            "triangles": triangles,
            "triangle_incidence_by_fiber": [triangle_incidence[i*q:(i+1)*q]
                                            for i in range(q)]}


def search(q, table, inv, seconds, node_limit):
    started = time.monotonic()
    a = [[-1] * q for _ in range(q)]
    for i in range(1, q):
        a[0][i] = a[i][0] = 0
    edges = list(itertools.combinations(range(2, q), 2))
    nodes = 0
    patterns_started = 0
    patterns_completed = 0

    def options(i, j):
        forbidden = 0
        # Completing edge i->j closes i,j,k,l exactly at the inverse
        # product of the three already assigned directed voltages.
        for k in range(q):
            if k in (i, j) or a[j][k] < 0:
                continue
            jk = a[j][k]
            for l in range(q):
                if l in (i, j, k) or a[k][l] < 0 or a[l][i] < 0:
                    continue
                z = inv[table[table[jk][a[k][l]]][a[l][i]]]
                forbidden |= 1 << z
        return [z for z in range(q) if not (forbidden >> z) & 1]

    def go(remaining):
        nonlocal nodes
        nodes += 1
        if nodes % 100 == 0 and (
            time.monotonic() - started >= seconds or nodes >= node_limit
        ):
            raise TimeoutError
        if not remaining:
            return [row[:] for row in a]
        best = None
        values = None
        for i, j in remaining:
            choices = options(i, j)
            if not choices:
                return None
            if values is None or len(choices) < len(values):
                best, values = (i, j), choices
        i, j = best
        rest = [e for e in remaining if e != best]
        for z in values:
            a[i][j], a[j][i] = z, inv[z]
            answer = go(rest)
            if answer is not None:
                return answer
        a[i][j] = a[j][i] = -1
        return None

    answer = None
    try:
        for row in itertools.combinations(range(q), q - 2):
            patterns_started += 1
            for j, z in enumerate(row, start=2):
                a[1][j], a[j][1] = z, inv[z]
            answer = go(edges)
            if answer is not None:
                status = "FOUND"
                break
            patterns_completed += 1
        else:
            status = "EXHAUSTED"
    except TimeoutError:
        status = "UNKNOWN_LIMIT"
    result = {"status": status, "nodes": nodes,
              "seconds": time.monotonic() - started,
              "patterns_started": patterns_started,
              "patterns_completed": patterns_completed,
              "patterns_total": math.comb(q, 2), "matrix": answer}
    if answer is not None:
        result["independent_graph_validation"] = validate(answer, table, inv)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("q", type=int)
    parser.add_argument("--group", choices=["cyclic", "elementary2", "s3"],
                        default="cyclic")
    parser.add_argument("--seconds", type=float, default=30)
    parser.add_argument("--nodes", type=int, default=100000000)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    assert args.q >= 3
    labels, table, inv = group(args.group, args.q)
    result = {"group": args.group, "q": args.q,
              "group_elements": labels, "multiplication_table": table,
              "inverse_table": inv,
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "requested_seconds": args.seconds, "node_limit": args.nodes,
              "formal_status": "NOT_LEAN_CERTIFIED"}
    result.update(search(args.q, table, inv, args.seconds, args.nodes))
    Path(args.output).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
