"""Validate all clipped histograms and interval endpoints, with optional full stream replay."""
import argparse
import gzip
import json
import re
import subprocess
from pathlib import Path
from aggregate_exact_union import audit

parser = argparse.ArgumentParser()
parser.add_argument("--replay", metavar="RECEIPT")
args = parser.parse_args()
here = Path(__file__).resolve().parent
records = json.loads(gzip.decompress((here / "receipts.json.gz").read_bytes()))
assert len(records) == 91
digest = re.compile("[0-9a-f]{64}")
chunks = byte_count = occurrences = 0
exceptions = []
for name, raw in sorted(records.items()):
    rows = [json.loads(line) for line in raw.splitlines()]
    final = rows[-1]
    lo, hi, r, m = (final[k] for k in ("lo", "hi", "residue", "modulus"))
    first = lo + (r - lo) % m
    last = hi - (hi - r) % m
    cap = final["clamp"]
    width = 1 + 2 * cap
    assert (first, last, width) == (final["first_n"], final["last_n"], final["witness_record_bytes"])
    assert digest.fullmatch(final["witness_stream_sha256"])
    steps = [item for item in rows[:-1] if "chunk" in item]
    candidates = [item for item in rows[:-1] if "candidate" in item]
    assert len(rows) == len(steps) + len(candidates) + 1
    sums = [0] * (cap + 1)
    next_n = first
    for i, item in enumerate(steps, 1):
        n = item["records"]
        assert 0 < n <= 4000000 and item["chunk"] == i and item["first_n"] == next_n
        assert item["last_n"] == next_n + (n - 1) * m
        assert item["witness_bytes"] == n * width and digest.fullmatch(item["witness_sha256"])
        assert 0 <= item["fallback"] <= n and sum(item["histogram"]) == n
        assert len(item["histogram"]) == len(sums)
        sums = [a + b for a,b in zip(sums,item["histogram"])]
        next_n = item["last_n"] + m
    assert next_n == last + m and sum(sums) == (last - first) // m + 1
    assert sums == final["histogram_clamped"] and sum(sums) == final["whole_progression_checked"]
    assert sum(sums[:3]) == 0
    assert sum(x["fallback"] for x in steps) == final["exact_full_fallback_count"]
    assert sum(sums[:cap]) == len(candidates)
    for row in candidates:
        assert first <= row["candidate"] <= last and row["candidate"] % m == r
        exceptions.append([name,row["candidate"],row["exact_distinct_prime_shifts"]])
    occurrences += sum(sums)
    chunks += len(steps)
    byte_count += sum(sums) * width
    if args.replay == name:
        command = [str(here/"bulk_witness"), str(lo), str(hi), str(r), str(m), "4000000",
                   str(final["max_prime_sieve_rows"]), str(cap), "-"]
        actual = subprocess.run(command,check=True,stdout=subprocess.PIPE).stdout
        assert actual == raw.encode()
if args.replay and args.replay not in records:
    parser.error("unknown receipt")
assert exceptions == [["ranked-exact-15.jsonl",436077899932483,3]]
expected = json.loads((here / "complete-union-audit.json").read_text())
assert json.loads(json.dumps(audit(records))) == expected
print(json.dumps({"receipts":len(records),"chunks":chunks,"summed_search_occurrences":occurrences,
                  "distinct_n":expected["total_distinct_integers"],"total_witness_stream_bytes":byte_count,
                  "rows_below_their_local_clamp":exceptions},indent=2))
