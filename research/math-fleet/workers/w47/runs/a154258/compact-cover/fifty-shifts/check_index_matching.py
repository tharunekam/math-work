"""Check sharp admissible fifty-shift matchings with independent exact integers."""
import json
from math import prod
from pathlib import Path

def main():
    certs = json.loads(Path(__file__).with_name("sharp-index-matching.json").read_text())
    primes = [p for p in range(2,51) if all(p%d for d in range(2,p))]
    fib = [0,1]
    for _ in range(180):
        fib.append(sum(fib[-2:]))
    for C in certs:
        k, e = C["k"], C["parity"]
        rows = [(r["s"],r["t"],int(r["x"])) for r in C["rows"]]
        H = int(C["height"])
        assert k == len(rows) == 50
        assert len({s for s,t,x in rows}) == len({t for s,t,x in rows}) == len({x for s,t,x in rows}) == k
        eligible_t = [t for t in range(2,len(fib)) if e == 0 or fib[t]%2]
        T = eligible_t[k-1]
        assert T == C["tmax"] and len(eligible_t[:k-1]) == 49
        assert H == max(x for s,t,x in rows) == fib[T]**2+1
        assert all(1 < s and 1 < t and x == fib[s]+fib[t]**2 for s,t,x in rows)
        assert all((x+1)%2 == e and (fib[s]%2 or fib[t]%2) for s,t,x in rows)
        A = int(C["common_residue"])
        assert int(C["primorial"]) == prod(primes)
        assert C["missing_residues"] == [[p,A%p] for p in primes]
        for p in primes:
            assert all((A-x)%p for s,t,x in rows)
        print("input parity",e,"50 distinct shifts, 50 distinct s, 50 distinct t; exact optimal height",H)

if __name__ == "__main__":
    main()
