"""Independently reconstruct all recorded model incidences and lookup keys."""
import argparse
import base64
import collections
import gzip
import hashlib
import json
import re
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capsule", type=Path)
    args = parser.parse_args()
    encoded = args.capsule.read_bytes()
    digest = hashlib.sha256(encoded).hexdigest()
    assert digest == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
    files = json.loads(encoded)["files"]

    def source(name):
        entry = files[name]
        data = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
        assert hashlib.sha256(data).hexdigest() == entry["sha256"]
        return data.decode()

    tables = source("AllProgramCore.lean")
    examples = source("PositiveCases.lean")
    vectors = [list(map(int, text.split(","))) for text in
               re.findall(r"#v\[([0-9,]+)\]", examples)[:6]]
    assert len(vectors) == 6 and all(sorted(v) == list(range(35)) for v in vectors)
    pattern = re.compile(
        r"\|\s+(\d+) => indexedWitness ([012]) (true|false) "
        r"(0x[0-9a-f]+) (0x[0-9a-f]+) (0x[0-9a-f]+) (0x[0-9a-f]+)"
    )
    seen = set()
    counts = collections.Counter()
    for key, tag, orientation, *maps in pattern.findall(tables):
        t = int(tag)
        flip = orientation == "true"
        permutation = lambda text: [(int(text, 16) >> (6 * i)) % 64 for i in range(35)]
        p, ip, l, il = map(permutation, maps)
        for i in range(35):
            assert ip[p[i]] == p[ip[i]] == il[l[i]] == l[il[i]] == i
        rows = [0] * 35
        cols = [0] * 35
        for x in range(35):
            for y in [x, vectors[t][x], vectors[t + 3][x]]:
                a, b = (p[y], l[x]) if flip else (p[x], l[y])
                assert not (rows[a] & (1 << b))
                rows[a] |= 1 << b
                cols[b] |= 1 << a
        assert all(row.bit_count() == 3 for row in rows + cols)
        adjacency = sum(row << (35*i) for i, row in enumerate(rows))
        assert adjacency % 4294967291 == int(key)
        assert int(key) not in seen
        seen.add(int(key))
        counts[tag + ":" + orientation] += 1
    assert len(seen) == 632
    print(json.dumps({
        "session_id": "sess-20261210-0059-a615", "status": "NUMERIC_MODEL_AUDIT_PASS",
        "capsule_sha256": digest, "number_of_distinct_keys": len(seen),
        "checked_inverse_equalities": 4 * 35 * len(seen),
        "reconstructed_incidences": 105 * len(seen), "counts": dict(sorted(counts.items())),
        "scope": "Each stored witness reconstructs a cubic incidence relation with its own unique lookup key. This is an independent data audit, not a Lean proof of those leaves or of the target."
    }))


if __name__ == "__main__":
    main()
