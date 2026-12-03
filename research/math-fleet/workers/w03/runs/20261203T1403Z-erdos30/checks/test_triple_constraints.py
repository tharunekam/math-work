"""Adversarial exact checks of the upper agent's first two identities.

This checks finite constructed inputs, not an asymptotic bound. Sparse support
comparison checks every nonzero instance without scanning a diameter-cubed box.
"""

from collections import Counter, defaultdict
from datetime import datetime, timezone
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

from exact_models import constructed_models


def associativity(model):
    rows, columns = defaultdict(list), defaultdict(list)
    for u, v in model.triples:
        rows[u].append(v)
        columns[v].append(u)

    # T(u,v) T(u+v,w).
    left = Counter()
    for u, v in model.triples:
        for w in rows[u+v]:
            left[u, v, w] += 1

    # T(u,v+w) T(v,w).
    right = Counter()
    for v, w in model.triples:
        for u in columns[v+w]:
            right[u, v, w] += 1
    assert left == right, (model.marks, left-right, right-left)
    assert all(value == 1 for value in left.values())
    assert len(left) == comb(model.k, 4)
    return len(left)


def restricted_matrix(model, H, K):
    rows, columns = defaultdict(set), defaultdict(set)
    for u, v in model.triples:
        if u <= H and v <= K:
            rows[u].add(v)
            columns[v].add(u)

    # Direct Gram multiplication from the observed columns, without using
    # middle-point ranks or the claimed rectangle decomposition.
    gram = Counter()
    for supported_rows in columns.values():
        for u in supported_rows:
            for uprime in supported_rows:
                gram[u, uprime] += 1
    trace_gram_square = sum(value * value for value in gram.values())

    expected = []
    for middle in model.marks:
        L = sum(0 < middle-a <= H for a in model.marks)
        R = sum(0 < a-middle <= K for a in model.marks)
        if L * R:
            expected.append(L * R)
    assert trace_gram_square == sum(x*x for x in expected)

    # Exact rank-one block identification supplies singular values squared
    # without floating point: equal row supports form one all-ones block.
    row_groups = Counter(frozenset(s) for s in rows.values())
    used_columns = set()
    observed = []
    for support, number_of_rows in row_groups.items():
        assert not used_columns.intersection(support)
        used_columns.update(support)
        observed.append(number_of_rows * len(support))
    assert sorted(observed) == sorted(expected), (model.marks, H, K, observed, expected)
    return {"H": H, "K": K, "rank": len(expected),
            "trace_gram_square": trace_gram_square,
            "nonzero_singular_values_squared": sorted(expected)}


def main():
    models = quadruples = restrictions = 0
    examples = []
    for metadata, model in constructed_models():
        model.check_incidence()
        quadruples += associativity(model)
        cutoffs = sorted({1, max(1, isqrt(model.diameter)),
                          max(1, model.diameter//3), model.diameter})
        cutoff_pairs = {(H, H) for H in cutoffs}
        cutoff_pairs |= {(cutoffs[1], model.diameter), (model.diameter, cutoffs[1])}
        for H, K in sorted(cutoff_pairs):
            result = restricted_matrix(model, H, K)
            restrictions += 1
            if len(examples) < 8 and H != K:
                examples.append({"construction": metadata, "marks": model.marks, **result})
        models += 1

    root = Path(__file__).resolve().parent
    report = {
        "checked_utc": datetime.now(timezone.utc).isoformat(),
        "status": "all exact finite checks passed",
        "scope": "Constructed examples only; identities also require the independent symbolic proof. No exponent improvement claimed.",
        "identities": {
            "associativity": "T(u,v)T(u+v,w)=T(u,v+w)T(v,w), u,v,w>0",
            "restricted_spectrum": "nonzero singular values squared of T restricted to u<=H,v<=K are the positive L_j(H)R_j(K), with multiplicity",
            "gram_square_trace": "tr[(T_{H,K} T_{H,K}^T)^2]=sum_j L_j(H)^2 R_j(K)^2",
        },
        "constructed_models": models,
        "nonzero_associativity_instances": quadruples,
        "boundary_restrictions": restrictions,
        "examples": examples,
        "source_sha256": {name: sha256((root/name).read_bytes()).hexdigest()
                          for name in ["exact_models.py", "test_triple_constraints.py"]},
    }
    (root/'triple-constraints-results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: report[k] for k in ["status", "constructed_models", "nonzero_associativity_instances", "boundary_restrictions"]}, indent=2))


if __name__ == '__main__':
    main()
