"""Independently regenerate the 4096-bit terminal list with OpenSSL."""
from bisect import bisect_right
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json
import os
import sys
from replay_terminal_openssl import FermatBaseTwo, prime

BITS = 4096
TRIAL = 1000
BASE_HASH = "c3cb84aecabe3f7401cb430f7d451097a6b4adfd9256f17c50c286c33fc80188"
SMALL = {p for p in range(2, TRIAL+1) if prime(p)}
PRIMORIAL = prod(SMALL)


def column(v):
    power = 53**v
    cap = ((1 << BITS)//power).bit_length()-1
    retained = []
    checks = 0
    fermat = FermatBaseTwo()
    try:
        for u in range(1, cap+1):
            if (not prime(u) if v == 0 else gcd(u,v) != 1):
                continue
            n = (power << u)-1
            if n < 3 or n == 53:
                continue
            if gcd(n,PRIMORIAL) != 1 and n not in SMALL:
                continue
            checks += 1
            if fermat.test(n):
                retained.append(u)
    finally:
        fermat.close()
    return v,checks,retained


def main(destination):
    destination.mkdir(exist_ok=True)
    powers = [1]
    while powers[-1]*53 <= 1 << BITS:
        powers.append(powers[-1]*53)
    top = len(powers)-1
    count = tests = weight = 0
    rows = []
    with ProcessPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        for v,checked,exponents in pool.map(column,range(top+1),chunksize=1):
            tests += checked
            count += len(exponents)
            for u in exponents:
                rows.append(f"{u} {v}\n")
                weight += top+1-bisect_right(powers,1 << u)
            if v%32 == 0:
                print(f"checked through column {v}", flush=True)
    target = {"bits":BITS,"trial":TRIAL,"max_log53":top,"terminal_candidates":count,
              "ordinary_capacity":weight,"full_capacity":weight+1+top}
    normalized = "".join(rows) + json.dumps(target,separators=(",",":")) + "\n"
    digest = sha256(normalized.encode("ascii")).hexdigest()
    if digest != BASE_HASH or (tests,count,weight)!=(220614,2478,1242190):
        raise ValueError((digest,tests,count,weight))
    result = {"bits":BITS,"trial":TRIAL,"max_log53":top,"fermat_tests":tests,**target}
    full = "".join(rows) + json.dumps(result,separators=(",",":")) + "\n"
    frozen = Path(__file__).with_name("terminal-4096-pairs.txt").read_bytes()
    if full.encode("ascii") != frozen:
        raise ValueError("OpenSSL and GMP terminal coordinates differ")
    (destination/"terminal-4096-pairs.txt").write_text(full)
    (destination/"openssl-replay.json").write_text(json.dumps({
        **result,"normalized_sha256":digest,"list_sha256":sha256(full.encode("ascii")).hexdigest(),
        "source_commit":os.environ.get("GITHUB_SHA")},indent=2)+"\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
