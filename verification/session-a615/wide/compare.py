"""Independent, reproducible bit-engine comparison. Not a Lean proof."""
import hashlib
import json
from random import Random

MASK = (1 << 35) - 1


def grow(stride, word, levels):
    for level in range(levels):
        word |= word << (stride << level)
    return word


def scatter(bits):
    heads = grow(35, 1, 5) | (grow(35, 1, 1) << 1120)
    assert heads == grow(35, 1, 6) % (1 << 1190)
    first = grow(34, bits % (1 << 34), 6) & heads
    return first | (((bits >> 34) % 2) << 1190)


def step(mat, bits):
    out = scatter(bits)
    out = mat & (grow(1, out, 5) | (grow(1, out, 2) << 31))
    for level in range(6):
        out |= out >> (35 << level)
    return out & MASK


def reference(mat, bits):
    out = 0
    for i in range(35):
        if bits & (1 << i):
            out |= (mat >> (i * 35)) & MASK
    return out


def check():
    digest = hashlib.sha256()
    cases = 0

    def sample(mat, bits):
        nonlocal cases
        expected = reference(mat, bits)
        actual = step(mat, bits)
        assert actual == expected, (mat, bits, expected, actual)
        digest.update(actual.to_bytes(5, "little"))
        cases += 1

    for row in range(35):
        for col in range(35):
            for selected in range(35):
                sample(1 << (row * 35 + col), 1 << selected)
    basis = cases
    gen = Random(4732)
    for _ in range(10000):
        sample(gen.getrandbits(1350), gen.getrandbits(48))
    for mat in [0, 1, (1 << 1225) - 1, (1 << 1400) - 1]:
        for bits in [0, 1, 1 << 34, (1 << 34) | 1, MASK, 1 << 35, (1 << 80) - 1]:
            sample(mat, bits)
    print(json.dumps({"session_id": "sess-20261210-0059-a615",
                      "status": "NUMERICAL_COMPARISON_ONLY",
                      "one_hot_matrix_and_vector": basis, "dense_and_boundary": cases - basis,
                      "checked": cases, "results_sha256": digest.hexdigest()}, indent=2))


if __name__ == "__main__":
    check()
