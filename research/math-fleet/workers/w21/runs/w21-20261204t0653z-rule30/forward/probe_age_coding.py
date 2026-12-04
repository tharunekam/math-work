#!/usr/bin/env python3
"""Finite probe of an explicit actual-age coding candidate; never a root proof."""
from collections import Counter
from datetime import datetime, timezone
import hashlib, json
from pathlib import Path

MAX_K = 14
LIMIT = 1 << MAX_K

def main():
    seen = {k: Counter() for k in range(1, MAX_K + 1)}
    first = {k: {} for k in seen}
    collision = {}
    centers = []
    row = 1
    for t in range(LIMIT):
        if t < 8:
            centers.append(bool((row >> t) & 1))
        for k, counts in seen.items():
            if t >= (1 << k):
                continue
            width = 4 * k
            word = (row >> t) & ((1 << (width + 1)) - 1)
            if word in first[k] and k not in collision:
                collision[k] = [first[k][word], t]
            first[k].setdefault(word, t)
            counts[word] += 1
        row = row ^ ((row << 1) | (row << 2))
    assert centers == [True, True, False, True, True, True, False, False]
    result = {
        "scope": "Finite actual-single-seed experiment; no unbounded conclusion or Lean proof.",
        "hypothesis_tested": "For k in the stated finite range, western words W_(4k)(t) at ages0<=t<2^k are distinct.",
        "source_encoding": "a_0=1; a_(t+1)=a_t XOR ((a_t<<1) OR (a_t<<2)); bit t+j is state t (-j).",
        "canonical_prefix_verified": centers,
        "max_k": MAX_K,
        "max_age_included": LIMIT - 1,
        "rows": [
            {"k": k, "window_radius": 4*k, "age_count": 1<<k,
             "distinct_words": len(counts), "max_multiplicity": max(counts.values()),
             "first_collision": collision.get(k)}
            for k, counts in seen.items()
        ],
        "uniform_hypothesis_proved": False,
        "full_target_proved": False,
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    out = Path(__file__).with_name("age-coding-probe.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
