"""Enumerate quartic CRT classes for the six possible largest proper orders."""
import argparse
import json
import math
import subprocess
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
common = run_path(str(root / "proper-parameter-range.py"))


def certificate(limit, executable):
    dataset = json.loads((root / "two-distinct-proper-orders.json").read_text())
    entries = []
    for case in dataset["cases"]:
        small = int(case["boundedCofactor"])
        support = [(int(a["p"]), a["e"]) for a in dataset["eligible"] if small % int(a["p"]) == 0]
        assert math.prod(p for p, _ in support) == small
        for order in map(int, case["onlyPossibleLargerProperOrders"]):
            forced = math.lcm(order, *(e for _, e in support))
            # Each verified prime occurs only once in this least common multiple.
            prime_list = sorted({e for _, e in support} | {int(q) for q in case["factorization"] if order % int(q) == 0})
            assert math.prod(prime_list) == forced
            period, classes = forced, [0]
            for p, _ in support:
                classes = common["join"](classes, period, common["roots_of_minus_one"](p), p)
                period *= p
            classes = sorted(common["join"](classes, period, [1,5,19,23], 24))
            period *= 24
            assert len(classes) == len(set(classes)) == 4**(1+len(support))
            for k in classes:
                assert k % forced == 0 and k % 24 in (1,5,19,23) and (k**4+1) % small == 0
            expected = sum((limit-k)//period+1 for k in classes if k <= limit)
            request = ' '.join(map(str,[small,order,limit,period,len(classes),*classes]))+'\n'
            got = json.loads(subprocess.check_output([executable], input=request, text=True))
            assert got["tested"] == expected
            entries.append({"smallCofactor":str(small),"largestProperOrder":order,"forcedDivisor":forced,
                            "period":str(period),"classCount":len(classes),**got})
    return {"limit":str(limit),"secondLargestDistinctProperOrderAtMost":28,"cases":entries,
            "testedWithMultiplicity":sum(v["tested"] for v in entries),"originalRootVerdict":None}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("executable")
    parser.add_argument("limit",type=int)
    args = parser.parse_args()
    print(json.dumps(certificate(args.limit,args.executable),indent=2))
