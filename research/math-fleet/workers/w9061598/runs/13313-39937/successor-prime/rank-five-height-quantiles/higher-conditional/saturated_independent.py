"""Verify the short saturated rows with independent rational arithmetic."""
import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
read = lambda name: json.loads((HERE / name).read_text(encoding="utf-8"))


def matrix_trace(trace, exponent, modulus):
    a, b, c, d = 1, 0, 0, 1
    for bit in bin(exponent)[2:]:
        a, b, c, d = ((a*a+b*c) % modulus, (a*b+b*d) % modulus,
                      (c*a+d*c) % modulus, (c*b+d*d) % modulus)
        if bit == "1":
            a, b, c, d = ((a*trace+b) % modulus, -a % modulus,
                          (c*trace+d) % modulus, -c % modulus)
    return (a+d) % modulus


def check_window(low, bits, end):
    floor = 1 << (bits-2)
    first = floor + (13313-floor) % 39936
    cutoff, huge, power = (1 << end)-1, (1 << 163)-1, 1 << 400
    roots = []
    for exponent in range(2, 10, 2):
        root = (1 << exponent)*first-1
        if root < cutoff:
            roots.append(root)
    def correction(q):
        return Fraction(q+1, q)
    result = Fraction(4194304,4196191) * math.prod(map(correction,low))
    result *= correction(power)**5 * correction(first*first) * correction(huge)
    result *= math.prod(map(correction,roots)) * correction(cutoff)**(11-len(roots))
    return result >= 1, roots


def main():
    fresh = read("saturated-r71.json")
    old = read("support-45-r-below-73.json")
    assert int(fresh["rStrictUpper"]) == 2**71
    assert fresh["prefixCount"] == 4874 and fresh["prefixNames"] == 761
    assert len(fresh["complete20"]) == 13
    union = set(read("first-21-union.json")["universe"])
    named = set(read("../../all-depth-regular-pool/large-tips/pool-63.json")["labels"])
    extra = list(map(int, fresh["extra"]))
    assert len(extra) == len(set(extra)) == 27
    pool = sorted(set(map(int, union | named | set(fresh["extra"]))) | {3,5,7,19,31,223,607})
    product = math.prod(pool)
    assert product.bit_length() == fresh["variable"]["poolBits"]
    for row in fresh["complete20"]:
        low = list(map(int,row["low"]))
        assert len(low) == 20 and low == sorted(set(low))
        assert max(low) < 2**73-1
        for end, audit in enumerate(row["checks"], 74):
            possible, roots = check_window(low,73,end)
            assert roots == list(map(int,audit["directRoots"]))
            assert possible == audit["possible"] == (end < row["end"])
        assert all(q in set(pool) for q in low)
        for band in row["options"]:
            for candidate in band["candidates"]:
                q = int(candidate["q"])
                assert q in set(pool) and 2**band["bits"]-1 <= q < 2**(band["bits"]+1)-1
                odd = q+1
                while odd % 2 == 0:
                    odd //= 2
                assert odd == math.prod(map(int,candidate["tips"]))*int(candidate["marks"])
    exponent = math.prod(extra)**16
    assert exponent.bit_length() == fresh["extensionBits"]
    for first, result in zip(old["fixed"],fresh["fixed"]):
        base = first["base"]
        n = (base**64+1)//2
        assert base == result["base"]
        u = matrix_trace(int(first["trace"]),exponent,n)
        assert u == int(result["trace"]) and math.gcd(u-2,n) == 1
    fixed = [(v**64+1)//2 for v in (13313,39937)]
    c, rem = divmod(2**3328+1,(2**256+1)*13313*39937)
    assert rem == 0 and all(math.gcd(x,product)==1 for x in [*fixed,c])
    for i, variable in enumerate(fresh["variable"]["variables"]):
        base = int(variable["base"])
        for step in variable["small"]:
            k = step["k"]
            y, rem = divmod(base**(1 << k)+3,4)
            assert rem == 0
            if step.get("larger"):
                assert y>product and y.bit_length()==step["layerBits"]
            else:
                assert math.gcd(y,product)==int(step["gcd"])
                assert (y//int(step["gcd"])).bit_length()==step["remainingBits"]>1
        for q in extra:
            e = (q-1 & -(q-1)).bit_length()-1
            assert all(pow(base,1 << k,q)!=q-1 for k in range([3,8][i],e))
    print("E1052_R71_INDEPENDENT_SATURATED_WINDOWS", len(fresh["complete20"]),
          "new", len(extra), "upper", 2**71)


if __name__ == "__main__":
    main()
