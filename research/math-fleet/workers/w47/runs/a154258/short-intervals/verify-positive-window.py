"""Verify the whole interval above 10^14 and its exact largest first shift."""
import hashlib
import json
import runpy
from pathlib import Path


def run(directory):
    dataset = directory / "positive-1e14"
    receipt = json.loads((dataset / "complete-window.json").read_bytes())
    census = runpy.run_path(str(directory / "verify-critical-census.py"))["census"]
    lucas = directory.parent / "large-candidates/hundred-million-anchor-lifts/verify_lucas_dictionary.py"
    helpers = runpy.run_path(str(lucas))
    X = receipt["interval"][0] - 1
    H = receipt["inputs"]
    assert X + H == receipt["interval"][1]
    _, stats, misses = census(X, H, [receipt["small_cutoff"]])
    assert sum(t["occupied"] for t in stats[0]["parities"]) == receipt["small_sieve_inputs"]
    assert len(misses) == receipt["remaining_inputs"]
    proved = [2]
    for part in receipt["chunks"]:
        helpers["check_chunk"](directory, part, proved)
    assert len(proved)-1 == receipt["nontrivial_prime_nodes"]
    primes = set(proved)
    binary = receipt["remaining_witness_binary"]
    data = (directory / binary["file"]).read_bytes()
    assert len(data) == binary["bytes"]
    git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert git_blob == binary["git_blob"]
    fib = [0,1]
    while fib[-1] <= X+H:
        fib.append(fib[-1]+fib[-2])
    cursor, n, largest = 0, X, 0
    for expected in misses:
        delta, cursor = helpers["read_uint"](data,cursor)
        s, cursor = helpers["read_uint"](data,cursor)
        t, cursor = helpers["read_uint"](data,cursor)
        n += delta
        assert n == int(expected) and delta > 0 and 2 <= s < len(fib) and 2 <= t < len(fib)
        assert fib[s] % 2 or fib[t] % 2
        shift = fib[s]+fib[t]**2
        assert n-shift in primes and (n-shift)%2 == 1
        largest = max(largest,shift)
    assert cursor == len(data)
    sharp = json.loads((dataset / "largest-least-shift.json").read_bytes())
    assert largest == sharp["least_shift"] and sharp["p"] in primes
    n = sharp["n"]
    s,t = sharp["s"],sharp["t"]
    assert X < n <= X+H and min(s,t) >= 2 and (fib[s]%2 or fib[t]%2)
    assert fib[s]+fib[t]**2==largest and sharp["p"]+largest==n and sharp["p"]%2
    smaller = {x + y*y for x in fib[2:] for y in fib[2:]
               if x + y*y < largest and (x%2 or y%2) and (n-x-y*y)%2}
    factors = sharp["proper_factors"]
    assert len(factors)==len(smaller)==sharp["smaller_distinct_admissible_shifts"]
    assert {x[0] for x in factors}==smaller
    for shift,factor in factors:
        residual=n-shift
        assert 1<factor<residual and residual%factor==0
    assert receipt["small_cutoff"] <= largest
    print(f"{H} inputs covered; {len(misses)} Lucas witnesses; {len(proved)-1} certified nodes")
    print(f"largest least shift {largest} at {n}; {len(smaller)} smaller odd residuals factored")


if __name__=="__main__":
    run(Path(__file__).resolve().parent)
