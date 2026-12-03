"""Exact tests of the boundary-sensitive triple-matrix trace identity."""

from collections import Counter, defaultdict
from datetime import datetime, timezone
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

from exact_models import SidonModel, constructed_models


def test(model, H):
    by_column = defaultdict(list)
    for u, v in model.triples:
        if u+v <= H:
            by_column[v].append(u)
    gram = Counter()
    for rows in by_column.values():
        for u in rows:
            for up in rows:
                gram[u, up] += 1
    actual = sum(value*value for value in gram.values())
    # Count bounded-diameter subsets through their unique minimum and maximum,
    # independently of the triple matrix and its middle-mark decomposition.
    F = {r: sum(comb(j-i-1, r-2)
                for i in range(model.k) for j in range(i+1, model.k)
                if model.marks[j]-model.marks[i] <= H)
         for r in (3, 4, 5)}
    expected = F[3]+4*F[4]+4*F[5]
    assert actual == expected, (model.marks, H, actual, F)
    return {"H": H, "trace": actual, "F3": F[3], "F4": F[4], "F5": F[5]}


def main():
    models = restrictions = 0
    for metadata, model in constructed_models():
        for H in sorted({0, 1, isqrt(model.diameter), model.diameter//3,
                         2*model.diameter//3, model.diameter-1, model.diameter}):
            test(model, H)
            restrictions += 1
        models += 1
    concrete = SidonModel((0, 1, 4, 10, 18))
    examples = [{"marks": concrete.marks, **test(concrete, H)} for H in (17, 18)]
    root = Path(__file__).resolve().parent
    report = {
        "checked_utc": datetime.now(timezone.utc).isoformat(),
        "status": "all exact finite checks passed",
        "identity": "tr[(M_H M_H^T)^2]=F3(H)+4F4(H)+4F5(H), M_H(u,v)=T(u,v)1_{u+v<=H}",
        "constructed_models": models,
        "boundary_restrictions": restrictions,
        "examples": examples,
        "scope": "Finite exact tests; the independent ordinary proof is in triple-matrix-review.md. No new asymptotic bound is claimed.",
        "source_sha256": {name: sha256((root/name).read_bytes()).hexdigest()
                          for name in ['exact_models.py', 'test_triangular_trace.py']},
    }
    (root/'triangular-trace-results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: report[k] for k in ['status', 'constructed_models', 'boundary_restrictions', 'examples']}, indent=2))


if __name__ == '__main__':
    main()
