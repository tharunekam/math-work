"""Independent integer verification of the finite rank-five residual obstruction.

Run after the JavaScript catalogue replay. This checks its final source-separation
inputs by ordinary matrix arithmetic and whole-integer gcds.
"""
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent.parent / "all-depth-regular-pool" / "large-tips"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def balanced_product(values):
    row = list(values)
    while len(row) > 1:
        row = [math.prod(row[i:i + 2]) for i in range(0, len(row), 2)]
    return row[0]


def trace(t, exponent, modulus):
    # The companion matrix has determinant one and trace t. Its arbitrary
    # powers stay in the subalgebra spanned by I and the companion matrix.
    c, s = 1, 0
    for bit in bin(exponent)[2:]:
        c, s = (c*c - s*s) % modulus, (s*(2*c + t*s)) % modulus
        if bit == "1":
            c, s = -s % modulus, (c + t*s) % modulus
    return (2*c + t*s) % modulus


def main():
    union = read(HERE / "first-21-union.json")
    record = read(HERE / "support-45-r-below-73.json")
    assert record["first21"] == union["stats"]
    assert len(set(union["universe"])) == 793
    old = set(map(int, read(PRIOR / "pool-63.json")["labels"]))
    extra = sorted(set(map(int, union["universe"])) - old)
    assert extra == list(map(int, union["added"]))
    assert len(extra) == 414
    product = balanced_product(sorted(old | set(extra) | {3, 5, 7, 19, 31, 223, 607}))
    assert product.bit_length() == record["variable"]["poolBits"] == 1193963
    exponent = balanced_product(extra) ** 16
    assert exponent.bit_length() == 448864
    saved = read(PRIOR / "separation-63.json")["fixed"]
    fixed = [(q**64 + 1) // 2 for q in [13313, 39937]]
    c, rem = divmod(2**3328 + 1, (2**256 + 1)*13313*39937)
    assert rem == 0
    for n in [*fixed, c]:
        assert math.gcd(product, n) == 1
    for n, reference, result in zip(fixed, saved, record["fixed"], strict=True):
        assert extra[0]**16 > n + 1
        target = trace(int(reference["residue"]), exponent, n)
        assert target == int(result["trace"])
        assert math.gcd(target - 2, n) == 1
        print("fixed secondary excluded", reference["base"], flush=True)
    for variable in record["variable"]["variables"]:
        for step in variable["small"]:
            k = step["k"]
            power = int(variable["base"]) ** (1 << k)
            layer, rem = divmod(power + 3, 4)
            assert rem == 0
            if step.get("larger"):
                assert layer > product and layer.bit_length() == step["layerBits"]
                continue
            common = math.gcd(layer, product)
            assert common == int(step["gcd"])
            assert layer // common > 1
            assert (layer // common).bit_length() == step["remainingBits"]
        print("variable secondary excluded", variable["base"], flush=True)
    assert record["rank"] == 5 and record["support"] == 45
    assert 21 + 11 + 1 > 32 and int(record["rUpperStrict"]) == 2**73
    print("INDEPENDENT_E1052_21_PLUS_11_PLUS_1", 2**73, flush=True)


if __name__ == "__main__":
    main()
