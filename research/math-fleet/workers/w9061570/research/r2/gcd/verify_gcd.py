"""Recompute the two finite gcd tables using the original decimal quotients."""
import json
import math
import sys
from pathlib import Path

def replay(data):
    families = [(740, 136, 199, 2391), (35730, 12460, 83338, 83339)]
    out = []
    for f, (a, first, slope, denominator) in enumerate(families):
        table = data["rows"][f]
        limit = len(table)
        max_distance = 12 if f == 0 else 16
        base = 10 ** slope
        numerator = a * 10 ** first + 1
        assert numerator % denominator == 0 and (base - 1) % denominator == 0
        scale = (base - 1) // denominator
        q = [numerator // denominator]
        for _ in range(limit + 1):
            q.append(base * q[-1] - scale)
        assert q[-1] * denominator == a * 10 ** (first + slope * (len(q) - 1)) + 1
        periods = []
        for d in range(1, limit + 1):
            row = table[d - 1]
            assert row["f"] == f and row["d"] == d and len(row["values"]) == d
            modulus = (base ** d - 1) // denominator
            assert base ** d == 1 + denominator * modulus
            for r, expected in enumerate(row["values"]):
                # Direct modular evaluation of the original quotient, independent
                # of the running recurrence used to generate the published table.
                power = pow(10, first + slope * r, modulus * denominator)
                quotient_residue = (a * power + 1) // denominator
                assert math.gcd(modulus, quotient_residue) == int(expected)
            if d < max_distance and any(x != "1" for x in row["values"]):
                periods.append(d)
        direct = 0
        for i, u in enumerate(q):
            for j in range(i+1, len(q)):
                d = j-i
                if d <= limit:
                    assert math.gcd(u, q[j]) == int(table[d-1]["values"][i % d])
                    direct += 1
        assert direct == data['direct'][f]['pairs']
        period = math.lcm(*periods)
        counts = {}
        for t in range(period):
            length = max_distance
            for j in range(1, max_distance):
                if any(table[j-i-1]["values"][(t+i)%(j-i)] != "1" for i in range(j)):
                    length = j
                    break
            counts[str(length)] = counts.get(str(length), 0) + 1
        sharp = data["sharp"][f]
        assert sharp["period"] == period and sharp["counts"] == counts
        out.append({"family": f, "full_modular_rows": limit*(limit+1)//2,
                    "original_pairs": direct, "period": period, "counts": counts})
    return out

if __name__ == "__main__":
    data=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(replay(data),sort_keys=True))
