"""Independent interval/CRT union calculation; does not import the search auditor.

The receipt checks certify their internal consistency, not regeneration of their
25 GB of witness streams. The mathematical primality method and finite samples
are reviewed separately. No Lean or full conjecture verdict is asserted here.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from math import gcd
import gzip
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PACKET = ROOT / "search/milestone-ap-union"


def egcd(a, b):
    old_r, r, old_s, s = a, b, 1, 0
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
    return old_r, old_s


def progression(lo, hi, r, m):
    assert m > 0
    first = r + ((lo - r + m - 1) // m) * m
    last = r + ((hi - r) // m) * m
    return None if last < first else (first, last, m)


def size(a):
    return 0 if a is None else (a[1] - a[0]) // a[2] + 1


def intersection(a, b):
    if a is None or b is None:
        return None
    x, y, m = a
    z, w, n = b
    d, inv = egcd(m, n)
    if (z - x) % d:
        return None
    multiple = n // d
    residue = x + m * (((z - x) // d * inv) % multiple)
    return progression(max(x, z), min(y, w), residue, m * multiple)


def audit():
    raw_bytes = (PACKET / "receipts.json.gz").read_bytes()
    documents = json.loads(gzip.decompress(raw_bytes))
    assert len(documents) == 91
    union_terms = {}
    total_occurrences = chunks = stream_bytes = 0
    fingerprint = re.compile(r"[0-9a-f]{64}\Z")
    names = []
    for name, text in sorted(documents.items()):
        lines = [json.loads(line) for line in text.splitlines()]
        final = lines[-1]
        a = progression(final["lo"], final["hi"], final["residue"], final["modulus"])
        assert a and a[:2] == (final["first_n"], final["last_n"])
        assert a[0] >= 50000000000001 and a[1] <= 1200000000000000
        cap = final["clamp"]
        assert cap in (3, 4)
        width = 1 + cap * 2
        assert final["witness_record_bytes"] == width
        assert fingerprint.fullmatch(final["witness_stream_sha256"])
        pos = a[0]
        histogram = [0] * (cap + 1)
        fallback = local_chunks = local_exceptions = 0
        for row in lines[:-1]:
            if "chunk" not in row:
                assert "candidate" in row
                assert a[0] <= row["candidate"] <= a[1]
                assert (row["candidate"] - a[0]) % a[2] == 0
                assert 3 <= row["exact_distinct_prime_shifts"] < cap
                local_exceptions += 1
                continue
            local_chunks += 1
            count = row["records"]
            assert row["chunk"] == local_chunks and 0 < count <= 4000000
            assert row["first_n"] == pos and row["last_n"] == pos + (count - 1) * a[2]
            assert row["witness_bytes"] == count * width
            assert fingerprint.fullmatch(row["witness_sha256"])
            assert len(row["histogram"]) == cap + 1
            assert all(type(v) is int and v >= 0 for v in row["histogram"])
            assert sum(row["histogram"]) == count
            assert 0 <= row["fallback"] <= count
            histogram = [u + v for u, v in zip(histogram, row["histogram"])]
            fallback += row["fallback"]
            pos += count * a[2]
        assert pos == a[1] + a[2]
        assert histogram == final["histogram_clamped"]
        assert sum(histogram) == size(a) == final["whole_progression_checked"]
        assert sum(histogram[:3]) == 0
        assert sum(histogram[:cap]) == local_exceptions
        assert fallback == final["exact_full_fallback_count"]
        # Generic finite-set inclusion/exclusion; no assumptions about which
        # parent contains a particular class or about disjointness groups.
        delta = defaultdict(int)
        delta[a] += 1
        for existing, coefficient in union_terms.items():
            common = intersection(existing, a)
            if common is not None:
                delta[common] -= coefficient
        for term, coefficient in delta.items():
            union_terms[term] = union_terms.get(term, 0) + coefficient
            if union_terms[term] == 0:
                del union_terms[term]
        total_occurrences += size(a)
        chunks += local_chunks
        stream_bytes += width * size(a)
        names.append({"name": name, "count": size(a), "clamp": cap})
    total = sum(coefficient * size(term) for term, coefficient in union_terms.items())
    expected = json.loads((PACKET / "complete-union-audit.json").read_text())
    assert total == expected["total_distinct_integers"] == 3149727524
    assert chunks == 878 and stream_bytes == 24958289920
    return {
        "source_receipts_sha256": sha256(raw_bytes).hexdigest(),
        "independent_algorithm": "incremental full inclusion-exclusion using extended Euclidean CRT",
        "records": len(documents), "chunks": chunks,
        "summed_search_occurrences": total_occurrences,
        "unique_integers": total,
        "witness_stream_bytes": stream_bytes,
        "surviving_inclusion_exclusion_terms": len(union_terms),
        "recorded_minimum_distinct_prime_shifts": 3,
        "regenerated_all_witness_bytes": False,
        "Lean_verified": False, "full_conjecture_proved": False,
        "progressions": names,
    }


if __name__ == "__main__":
    result = audit()
    output = Path(__file__).with_name("progression-union-independent.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "progressions"}, indent=2))
