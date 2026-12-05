"""Cross-check the search summary, independent replay and exact witness packet."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path


def check(directory):
    result = json.loads((directory / "result.json").read_bytes())
    replay = json.loads((directory / "replay.json").read_bytes())
    raw = gzip.decompress((directory / "evidence.json.gz").read_bytes())
    packet = json.loads(raw)
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == result["evidence_sha256"] == replay["evidence_sha256"]
    assert packet["domain"] == result["domain"] == replay["domain"]
    assert packet["small_prime_survivors"] == result["small_prime_survivors"] == replay["sieve_survivors"]
    rows = packet["rows"]
    for row in rows:
        fail = row["first_failure"]
        assert fail is None or (type(fail) is int and 1 <= fail < row["n"] and len(row["tests"]) == fail)
    assert len({row["v"] for row in rows}) == len(rows)
    assert len(rows) == result["certified_joint_tuples"] == replay["certified_joint_tuples"]
    assert len(packet["prime_certificates"]) == result["primes_certified"] == replay["certified_primes"]
    assert len(rows) + len(packet["base2_pseudoprime_tuple_rejections"]) == result["base2_survivors"] == packet["base2_survivors"]
    histogram = Counter("null" if row["first_failure"] is None else str(row["first_failure"]) for row in rows)
    assert dict(histogram) == result["histogram"] == replay["first_failure_histogram"]
    assert histogram["null"] == result["full_witnesses"] == replay["full_witnesses"]
    best = max(rows, key=lambda row: (row["first_failure"] is None, row["first_failure"] or 0, -row["n"]), default=None)
    assert best == result["best"] == replay["best"]
    assert sum(bool(row["dyadic_extension_16"]) for row in rows) == result["optional_dyadic_16"]
    assert sum(bool(row["dyadic_extension_16"] and row["dyadic_extension_32"]) for row in rows) == result["optional_dyadic_16_and_32"]
    print(f"Validated {result['domain']['count']} indices, {len(rows)} prime tuples, {result['full_witnesses']} full witnesses.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    check(parser.parse_args().directory)
