"""Check the finite filter of the verified GIMPS exponent catalogue."""
import argparse
import json
from pathlib import Path
import re
from urllib.request import Request, urlopen

CATALOGUE = "https://www.mersenne.org/primes/"
MILESTONES = "https://www.mersenne.org/report_milestones/"
LIMIT = 84_267_107


def get(url):
    with urlopen(Request(url, headers={"User-Agent": "catalogue-verification/1"}), timeout=30) as response:
        return response.read().decode()


def current():
    html = get(CATALOGUE)
    rows = re.findall(r'<tr id="row_m(\d+)"[^>]*>.*?</td><td[^>]*>2<sup><a href="/M(\d+)"', html, re.S)
    rows = [(int(i), int(e)) for i, e in rows if int(e) < LIMIT]
    report = get(MILESTONES)
    stripped = re.sub(r'<[^>]*>', '', report).replace('&nbsp;', ' ').replace('&#8239;', ' ')
    found = re.search(r'All exponents below ([0-9,\s]+) have been tested and verified', stripped)
    if not found or int(re.sub(r'\D', '', found.group(1))) < LIMIT:
        raise ValueError('Could not verify the cutoff from the GIMPS milestones report')
    return rows


def factor(n):
    factors = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0)+1
            n //= d
        d += 1
    if n > 1:
        factors[n] = factors.get(n, 0)+1
    return factors


def check(rows):
    if [i for i,_ in rows] != list(range(1,52)) or rows[-1][1] != 82_589_933:
        raise ValueError('Unexpected catalogue ordinals')
    if any(a >= b for (_,a),(_,b) in zip(rows, rows[1:])):
        raise ValueError('Unordered exponent catalogue')
    survivors = []
    for i,e in rows:
        if e<23:
            continue
        s = (e-1)//2
        f = factor(s)
        if len(f) == 1 and min(f) >= 11:
            survivors.append((i,e,s,f))
    if survivors != [(11,107,53,{53:1})] or pow(4,54,11)!=3 or 4**54-3<=11:
        raise ValueError('Unexpected prime-power case')
    return {"exclusive_verified_exponent": LIMIT, "minimum_uncharged_s": (LIMIT-1)//2,
            "last_verified_catalogue_ordinal": len(rows),
            "eligible_exponents": [107], "parent_proper_divisor": 11}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("--live", action="store_true")
    args = parser.parse_args()
    rows = [tuple(row) for row in json.loads(args.snapshot.read_text())["indexed_exponents"]]
    if args.live and current() != rows:
        raise ValueError("Live catalogue differs from the recorded range")
    print(json.dumps(check(rows), indent=2))
