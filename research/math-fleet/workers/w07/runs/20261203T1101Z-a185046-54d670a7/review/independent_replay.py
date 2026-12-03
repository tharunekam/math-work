"""Independently replay the certificate embedded in the exact submitted Lean source.

Run with Python, NumPy, and SymPy. No producer, generator, or replay file is imported.
"""

import ast
import hashlib
import json
import math
import re
from pathlib import Path

import numpy as np
from sympy import isprime


ROOT = Path(__file__).resolve().parents[1]
EXPECTED = "a6efbeb54e639be659b9a30ac510c48038b6364e783c4a06c2ecb9d2c2fa37e9"
ARCHIVE = ROOT / "receipts/20261203T115355Z/source.lean"
PROOF = ARCHIVE if ARCHIVE.is_file() else ROOT / "proofs/oeis-a185046.R2.H1.lean"
SOURCE = PROOF.read_text()
WIDTH = 32768
SIZE = 2500001


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def definition(name):
    return re.search(
        rf"\bdef {name}\b[^\n]*? :=\s*(.+?)(?:\n\n|\Z)", SOURCE, re.S
    ).group(1).strip()


def select_tree(expression, keys):
    """Interpret the binary conditionals used to dispatch on a natural number k."""
    tokens = iter(re.findall(r"0x[0-9a-f]+|pieceChunk\d+|\d+|[()]|if|k|<|then|else", expression))

    def expect(s):
        assert next(tokens) == s

    def parse():
        first = next(tokens)
        if first != "(":
            return first
        for tok in ("if", "k", "<"):
            expect(tok)
        bound = int(next(tokens))
        expect("then")
        left = parse()
        expect("else")
        right = parse()
        expect(")")
        return bound, left, right

    tree = parse()
    assert next(tokens, None) is None
    results = []
    for k in keys:
        branch = tree
        while isinstance(branch, tuple):
            bound, left, right = branch
            branch = left if k < bound else right
        results.append(branch)
    return results


def big_constant(name):
    expression = definition(name).replace("<<<", "<<").replace("|||", "|")

    def read(node):
        if isinstance(node, ast.Constant):
            assert type(node.value) is int and node.value >= 0
            return node.value
        assert isinstance(node, ast.BinOp)
        x, y = read(node.left), read(node.right)
        if isinstance(node.op, ast.LShift):
            return x << y
        assert isinstance(node.op, ast.BitOr)
        return x | y

    return read(ast.parse(expression, mode="eval").body)


def read_code(word, widths):
    offset = 0
    for depth, width in enumerate(widths):
        terminal = depth == len(widths) - 1
        if terminal or not ((word >> depth) & 1):
            tag_width = depth if terminal else depth + 1
            field = (word >> tag_width) & ((1 << width) - 1)
            return offset + field, word >> (tag_width + width)
        offset += 1 << width
    raise AssertionError("exhausted code")


def inspect_artifacts():
    assert digest(PROOF.read_bytes()) == EXPECTED
    manifest = (ROOT / "dense/production503/config.json").read_bytes()
    assert digest(manifest) == "4786a65f6d5bbf7e8fa8e9764ef342859735a85acf40f28bdd9e331002feabac"
    parts = []
    for part in json.loads(manifest)["full_parts"]:
        raw = (ROOT / part["name"]).read_bytes()
        assert digest(raw) == part["sha256"] and len(raw) == part["bytes"]
        parts.append(raw)
    assert PROOF.read_bytes() == b"import OMAReductions.R_oeis_a185046_R2\n\n" + b"\n\n".join(parts)
    originals = {}
    for filename, blob in [
        ("oeis-a185046.lean", "58894b2e22681a0f95a2e265c2384c74cf9b3e5b"),
        ("oeis-a185046.R2.lean", "f7eea5b7f2662939a042810c8092122d6c5454df"),
    ]:
        content = (ROOT / "scout" / filename).read_bytes()
        git_blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        assert git_blob == blob
        originals[filename] = blob
    assert re.findall(r"^import\s+(\S+)", SOURCE, re.M) == ["OMAReductions.R_oeis_a185046_R2"]
    assert len(re.findall(r"^theorem OMA\.solution : OMA\.R_oeis_a185046_R2\.H1 := by$", SOURCE, re.M)) == 1
    assert not re.search(r"\b(sorry|admit|axiom|axioms|unsafe|trustCompiler|native_decide|extern|implemented_by|elab|macro|run_tac|ofReduceBool|sorryAx)\b", SOURCE)
    assert sorted(set(re.findall(r"^set_option (\S+)", SOURCE, re.M))) == ["maxHeartbeats", "maxRecDepth"]
    assert list(map(int, re.findall(r"exact atBlock b (\d+) \(by omega\) \(by decide \+kernel\)", SOURCE))) == list(range(77))
    return dict(source_sha256=EXPECTED, bytes=PROOF.stat().st_size, manifest_sha256=digest(manifest), source_blobs=originals)


def replay_dense():
    trial = sum([ast.literal_eval(definition(f"trialChunk{i}")) for i in range(16)], [])
    assert re.findall(r"trialChunk(\d+)", definition("trialDs")) == list(map(str, range(16)))
    assert trial == [d for d in range(2, 7977) if isprime(d)]
    dense = sum(ast.literal_eval(definition("densePs").removeprefix("List.flatten").strip()), [])
    assert dense == [p for p in range(3, 504) if isprime(p)]
    limit = (max(dense) ** 3 - 1) // 2
    # Odd-number Eratosthenes array, independent of the trial masks and periods.
    odd_prime = np.ones((limit + 1) // 2, dtype=np.bool_)
    odd_prime[0] = False
    for d in range(3, math.isqrt(limit) + 1, 2):
        if odd_prime[d // 2]:
            odd_prime[d * d // 2 :: d] = False
    oracle = np.zeros(SIZE, dtype=np.bool_)
    for p in dense:
        t = (p**3 - 1) // 2
        if 0 <= t - 2 < SIZE:
            oracle[t - 2] = True
        start = (t - 1) % 2
        indices = range(start, min(t - 2, SIZE), 2)
        hi = (t - start) // 2
        if indices:
            oracle[start:indices.stop:2] |= odd_prime[hi + 1 - len(indices):hi + 1][::-1]

    full = (1 << WIDTH) - 1
    periods = {d: ((1 << (d * ((WIDTH + d - 1) // d))) - 1) // ((1 << d) - 1) for d in trial}
    dense_counts = []
    for start in range(0, SIZE, WIDTH):
        mask = 0
        for p in dense:
            top = max(0, (p**3 - 1) // 2 - start)
            valid = (1 << min(WIDTH, max(0, top - 1))) - 1
            if not valid:
                continue
            strikes = 0
            for d in trial:
                upper = top - d * d + 1
                if upper <= 0:
                    break
                proposed = periods[d] << (top % d)
                strikes |= proposed & ((1 << upper) - 1) if upper < WIDTH else proposed
            mask |= valid ^ (valid & strikes)
        n = min(WIDTH, SIZE - start)
        packed = np.packbits(oracle[start:start+n], bitorder="little").tobytes()
        assert int.from_bytes(packed, "little") == mask & (full if n == WIDTH else (1 << n) - 1)
        dense_counts.append(int(oracle[start:start+n].sum()))
    return oracle, dense_counts


def replay_sparse():
    chunks = select_tree(definition("pieces"), range(39))
    assert chunks == [f"pieceChunk{i}" for i in range(39)]
    pieces = sum([ast.literal_eval(definition(chunk)) for chunk in chunks], [])
    prime_words = [int(word, 16) for word in select_tree(definition("primeWord"), range(13))]
    middle, common = big_constant("middle"), big_constant("common")
    assert len(pieces) == 1221
    mask = np.zeros(SIZE, dtype=np.bool_)
    primes, highs, low_count, max_q = set(), 0, 0, 0
    for k, word in enumerate(pieces):
        last = count = 0
        products = [1, 1]
        while word > 1:
            step, word = read_code(word, [5, 6, 7, 8, 11])
            rank, word = read_code(word, [4, 5, 6, 7, 8])
            last += step
            count += 1
            assert last < 2048 and count <= 134
            i = k * 2048 + last
            p = (prime_words[rank // 32] >> (14 * (rank % 32))) % 16384
            m = 2 * i + 1
            q = (p**3 - m) // 2
            assert 2 <= p < 12544 and isprime(p) and math.gcd(p, math.factorial(111)) == 1
            assert 1 < q < 966367641600 and isprime(q) and m + 2 * q == p**3
            assert 0 <= i < SIZE and not mask[i]
            mask[i] = True
            primes.add(p)
            max_q = max(max_q, q)
            tier = int(q >= 3774873600)
            products[tier] *= q
            highs += tier
            low_count += 1 - tier
        assert word == 1 and math.gcd(products[0], middle) == 1 and common % products[1] == 0
    for s in range(64):
        section = 30 * math.prod(30*k+r for k in range(s*512,(s+1)*512) for r in (1,7,11,13,17,19,23,29))
        assert math.gcd(common, section) == 1
        if s < 4:
            assert middle % section == 0
    return mask, dict(total=int(mask.sum()), distinct_p=len(primes), min_p=min(primes), max_p=max(primes), max_q=max_q, high=highs, low=low_count, source_pieces=len(pieces), wheel_sections=64)


def main():
    result = inspect_artifacts()
    dense, counts = replay_dense()
    sparse, stats = replay_sparse()
    cubes = np.zeros(SIZE, dtype=np.bool_)
    for c in range(1, 172, 2):
        i = (c**3 - 1) // 2
        if i < SIZE:
            cubes[i] = True
    assert np.all((dense | sparse) | cubes)
    assert not np.any((dense | cubes) & sparse)
    result.update(dense_total=int(dense.sum()), dense_per_block=counts, sparse=stats,
                  cubes=int(cubes.sum()), cubes_with_dense_witness=int((cubes & dense).sum()),
                  odd_indices=SIZE, noncubes=SIZE-int(cubes.sum()), uncovered=0,
                  block_count=len(counts), full_block_width=WIDTH, final_block_size=SIZE%WIDTH)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
