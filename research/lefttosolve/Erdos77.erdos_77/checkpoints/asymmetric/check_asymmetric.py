"""Check signed-degree bounds on every labeled graph through order six."""

import hashlib
import itertools
import json
from pathlib import Path


def graph_code(order, mask):
    width = max(1, (order * (order - 1) // 2 + 3) // 4)
    return f"{order}:{mask:0{width}x}"


def record(order, mask):
    edges = list(itertools.combinations(range(order), 2))
    red = [0] * order
    for bit, (i, j) in enumerate(edges):
        if mask >> bit & 1:
            red[i] |= 1 << j
            red[j] |= 1 << i
    blue = [((1 << order) - 1) ^ (1 << i) ^ row for i, row in enumerate(red)]
    signed = [r.bit_count() - b.bit_count() for r, b in zip(red, blue)]
    max_common = [0, 0]
    triangles = 0
    for bit, (i, j) in enumerate(edges):
        color = int(bool(mask >> bit & 1))
        neighbors = red if color else blue
        common = (neighbors[i] & neighbors[j]).bit_count()
        max_common[color] = max(max_common[color], common)
        triangles += 2 * common
    a, b = 1 + max_common[1], 1 + max_common[0]
    residual = sum((3 * x - (a - b)) ** 2 for x in signed)
    delta = (a - b) ** 2
    shape = 3 * (order - 1) * (order - 1 - 2 * (a + b))
    cap = (a + b - 2) * order * (order - 1) + (a - b) * sum(signed)
    assert 2 * triangles <= cap
    assert 4 * triangles + 6 * order ** 2 == order ** 3 + 5 * order + 3 * sum(x*x for x in signed)
    assert order * (delta - shape) - residual == 6 * (cap - 2 * triangles)
    lower = order - 1 - max(row.bit_count() for row in blue)
    upper = max(row.bit_count() for row in red)
    admissible = [2 * d - (order - 1) for d in range(lower, upper + 1)]
    assert all(x in admissible for x in signed)
    window_minimum = min((3 * x - (a - b)) ** 2 for x in admissible)
    assert order * window_minimum <= residual
    assert shape + window_minimum <= delta
    has_blue_four = any(
        all(blue[i] >> j & 1 for i, j in itertools.combinations(four, 2))
        for four in itertools.combinations(range(order), 4)
    )
    avoids_34 = max_common[1] == 0 and not has_blue_four
    if avoids_34:
        assert max_common[0] <= 2 and max(r.bit_count() for r in red) <= 3
    return dict(
        graph=graph_code(order, mask), red_cap=a, blue_cap=b,
        ordered_triangles=triangles, signed_degrees=signed,
        red_degree_interval=[lower, upper], square_residual=residual,
        degree_window_minimum=window_minimum,
        residual_tight=order * (delta - shape) == residual,
        avoids_red_3_blue_4=avoids_34,
    )


def add_hash(digest, value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")
    digest.update(data + b"\n")


def census():
    totals = dict(labeled_graphs=0, distinct_edge_caps=0, residual_tight=0,
                  positive_window_minimum=0, avoids_red_3_blue_4=0)
    per_order, equality_graphs = {}, []
    all_records = hashlib.sha256()
    for order in range(2, 7):
        count = 1 << (order * (order - 1) // 2)
        counts = dict.fromkeys(totals, 0)
        hashes = {name: hashlib.sha256() for name in ["records", "unequal_caps", "equalities", "avoiders_34"]}
        for mask in range(count):
            rec = record(order, mask)
            add_hash(all_records, rec)
            add_hash(hashes["records"], rec)
            counts["labeled_graphs"] += 1
            if rec["red_cap"] != rec["blue_cap"]:
                counts["distinct_edge_caps"] += 1
                add_hash(hashes["unequal_caps"], rec["graph"])
            if rec["residual_tight"]:
                counts["residual_tight"] += 1
                equality_graphs.append(rec["graph"])
                add_hash(hashes["equalities"], rec["graph"])
            if rec["degree_window_minimum"] > 0:
                counts["positive_window_minimum"] += 1
            if rec["avoids_red_3_blue_4"]:
                counts["avoids_red_3_blue_4"] += 1
                add_hash(hashes["avoiders_34"], rec["graph"])
        for key in totals:
            totals[key] += counts[key]
        per_order[str(order)] = dict(counts=counts, sha256={k:h.hexdigest() for k,h in hashes.items()})
    assert [totals[k] for k in ["labeled_graphs","distinct_edge_caps","residual_tight"]] == [33866,28188,156]
    degrees = range(4)
    errors = [(3 * (2 * d - 8) + 2) ** 2 for d in degrees]
    degree_hash = hashlib.sha256()
    least_total, count = None, 0
    for vector in itertools.product(degrees, repeat=9):
        total = sum(errors[d] for d in vector)
        assert total > 9 * (1 - 3) ** 2
        least_total = total if least_total is None else min(least_total, total)
        degree_hash.update(bytes(vector))
        count += 1
    edges = list(itertools.combinations(range(8), 2))
    wagner = sum(1 << i for i,(v,w) in enumerate(edges) if w - v in (1,4,7))
    witness = record(8, wagner)
    assert witness["avoids_red_3_blue_4"]
    return dict(
        schema=1,
        graph_encoding="n:lowercase hexadecimal mask padded to ceil(binomial(n,2)/4) digits. Bit i is red exactly when set. Bits start at zero in the lexicographic list of unordered pairs on 0,...,n-1.",
        hashing="Records or graph identifiers in increasing n and mask order, compact ASCII JSON with sorted keys and one LF per record. Degree vectors are concatenated as nine unsigned bytes in lexicographic order.",
        totals=totals, by_order=per_order, all_records_sha256=all_records.hexdigest(),
        exact_residual_equality_graphs=equality_graphs,
        order_nine_34=dict(red_cap=1, blue_cap=3, red_degree_range=[0,3], signed_degree_by_red_degree=[-8,-6,-4,-2],
                           pointwise_errors=errors, degree_vectors=count, minimum_total_error=least_total,
                           maximum_permitted_total=36, vectors_sha256=degree_hash.hexdigest()),
        eight_vertex_witness=witness,
    )


if __name__ == "__main__":
    print(json.dumps(census(), sort_keys=True, indent=2))
