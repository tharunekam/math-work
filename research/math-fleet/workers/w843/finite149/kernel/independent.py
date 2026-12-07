"""Independently replay the complete 149-cutoff certificate with integer arithmetic."""
import hashlib
import json
from math import gcd, prod
from pathlib import Path
import sys

PRIMES = [n for n in range(2, 150) if all(n % p for p in range(2, n))]
WIDTH = 432

def require(condition, message):
    if not condition:
        raise ValueError(message)

def labels(wheel):
    out = [(0,)]
    for p in wheel[1:]:
        out = [(*row, r) for row in out for r in range(p)]
    return {"-".join(map(str, row[1:])) for row in out}

def transport(plan):
    wheel = plan["fixed_primes"]
    representatives = set(plan["representatives"])
    require(wheel == PRIMES[:len(wheel)] and plan["cutoff"] == 149
            and plan["width"] == WIDTH, "incorrect transport modulus")
    seen = set(representatives)
    site_tests = 0
    congruences = 0
    for row in plan["transports"]:
        source, target = row["source"], row["target"]
        require(source in representatives and target not in seen, "bad affine class")
        a = [0, *map(int, source.split("-"))]
        b = [0, *map(int, target.split("-"))]
        sign, shift = row["sign"], row["shift"]
        require(sign in (-1,1) and len(a) == len(b) == len(wheel), "invalid affine map")
        for p, old, new in zip(wheel, a, b, strict=True):
            require(0 <= old < p and 0 <= new < p and (sign*(new-shift)) % p == old,
                    "fixed residue does not pull back")
        for n in range(1, WIDTH+1):
            if any(n % p == residue for p, residue in zip(wheel,a,strict=True)):
                continue
            move = sign*n + shift
            require(1 <= move <= WIDTH, "a required site left the interval")
            require(all(move % p != r for p,r in zip(wheel,b,strict=True)),
                    "required affine image is already in a fixed target class")
            for p in PRIMES:
                target_residue = move % p
                require((sign*(target_residue-shift)) % p == n % p, "moving residue failed")
                congruences += 1
            site_tests += 1
        seen.add(target)
    require(seen == labels(wheel) and len(seen) == plan["profiles"], "missing profile")
    return {"profiles":len(seen),"sources":len(representatives),
            "maps":len(plan["transports"]),"required_sites":site_tests,
            "congruences":congruences}

def tree(node, prefix):
    if node.get("type") == "weights":
        weights = {}
        for n, weight in node["sites"]:
            require(type(n) is int and 1 <= n <= WIDTH and n not in weights
                    and type(weight) is int and weight > 0, "invalid weight")
            require(all(n % p != r for p,r in zip(PRIMES,prefix)), "fixed residue hit")
            weights[n] = weight
        total = sum(weights.values())
        capacity = 0
        for p in PRIMES[len(prefix):]:
            by_residue = {}
            for n, val in weights.items():
                residue = n % p
                by_residue[residue] = by_residue.get(residue,0) + val
            capacity += max(by_residue.values(), default=0)
        require(total > capacity, "nonpositive integer obstruction")
        return (1,0,total-capacity,len(weights))
    prime = PRIMES[len(prefix)]
    require(node["prime"] == prime and len(node["children"]) == prime,
            "incomplete prime split")
    children = [tree(sub, (*prefix,r)) for r,sub in enumerate(node["children"])]
    return (sum(x[0] for x in children), 1+sum(x[1] for x in children),
            min(x[2] for x in children),sum(x[3] for x in children))

def main():
    family = Path(__file__).resolve().parents[1]
    read = lambda name: json.loads((family/name).read_bytes())
    witness, sealed = read("witness149.json"), read("sealed.json")
    plans = [read("plan-seven.json"),read("plan-eleven.json")]
    maps = list(map(transport,plans))
    names = set(plans[1]["representatives"])
    require(set(sealed) == names and len(names) == 173, "unproved source classes remain")
    half_profiles = {label+"-"+str(r) for label in plans[0]["representatives"] for r in range(11)}
    pullback = {row["target"]:row["source"] for row in plans[1]["transports"]}
    require({pullback.get(k,k) for k in half_profiles} == names, "incomplete seven-class composition")
    require(witness["primes"] == PRIMES and witness["prime_index"] == 35 and
            witness["length"] == 431 and witness["width"] == WIDTH, "wrong lower witness")
    period = prod(PRIMES)
    low, high = map(int,witness["endpoints"])
    require(int(witness["period"]) == period and high-low == WIDTH and
            gcd(low,period) == gcd(high,period) == 1 and len(witness["divisors"]) == 431 and
            witness["residues"] == [(-low)%p for p in PRIMES] and int(witness["shift"]) % period == (-low)%period,
            "lower endpoints or CRT assignment differ")
    for n,p in enumerate(witness["divisors"],1):
        require(p in PRIMES and (low+n)%p == 0, "old CRT gap is not covered")
    for n in range(1, WIDTH+1):
        flip = WIDTH+1-n
        require(1 <= flip <= WIDTH and flip%2 != n%2, "parity reflection differs")
        for p in PRIMES:
            require((WIDTH+1-flip%p)%p == n%p, "parity reflection fails at a prime")
    all_rows = []
    for label, row in sorted(sealed.items()):
        require(row["file"] == "certificates/"+label+".json" or
                row["file"] == "direct/"+label+".json", "unexpected source location")
        raw = (family/row["file"]).read_bytes()
        checksum = hashlib.sha256(raw).hexdigest()
        require(checksum == row["sha256"], "certificate hash differs")
        proof = json.loads(raw)
        prefix = [0,*map(int,label.split("-"))]
        require(proof["profile"] == prefix and proof["cutoff"] == 149 and proof["length"] == WIDTH,
                "wrong source assignment")
        leaves,splits,margin,sites = tree(proof["tree"],tuple(prefix))
        for key,val in {"leaves":leaves,"splits":splits,"least_margin":margin,"weighted_sites":sites}.items():
            require(val == row["proof"][key], "source proof aggregate differs")
        all_rows.append({"label":label,"sha256":checksum,"leaves":leaves,"splits":splits,
                         "least_margin":margin,"weighted_sites":sites})
    ordered_sources = hashlib.sha256("".join(row["label"]+" "+row["sha256"]+"\n"
        for row in all_rows).encode("ascii")).hexdigest()
    require(ordered_sources == "d6fd826a722e8ca7e39c65b189a765722198d9c4185752d80a3e3b158554b8bc", "frozen 173-source catalogue differs")
    require(sum(row["leaves"] for row in all_rows) == 21881
            and sum(row["splits"] for row in all_rows) == 1085
            and sum(row["weighted_sites"] for row in all_rows) == 1454504,
            "global integer proof inventory differs")
    result = {"ordered_source_catalogue_sha256":ordered_sources,"cutoff":[149,150],"value":431,"independent_integer_replay":True,
              "lean_kernel_verdict":None,"lower_covered":431,"rejected_width":432,
              "parity_congruences":WIDTH*len(PRIMES),"affine_replays":maps,
              "complete_sources":len(all_rows),"leaves":sum(r["leaves"] for r in all_rows),
              "minimum_margin":min(r["least_margin"] for r in all_rows),"sources":all_rows}
    Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+"\n")
    print("W843_INDEPENDENT_INTEGER",len(all_rows),result["leaves"],result["minimum_margin"])

if __name__ == "__main__":
    main()
