"""Exhaustive and deterministic finite checks for the characteristic-two cubic identities."""
import itertools
import json
import random


class Field:
    def __init__(self, modulus):
        self.q = 1 << (modulus.bit_length() - 1)
        self.modulus = modulus
        self.mul = [[self.product(i, j) for j in range(self.q)] for i in range(self.q)]
        self.inv = [0] + [next(j for j in range(1, self.q) if self.mul[i][j] == 1)
                          for i in range(1, self.q)]

    def product(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a >= self.q:
                a ^= self.modulus
            b >>= 1
        return result

    def sqrt(self, a):
        return next(i for i in range(self.q) if self.mul[i][i] == a)


def evaluate(F, poly, value):
    result = 0
    for coefficient in reversed(poly):
        result = F.mul[result][value] ^ coefficient
    return result


def ext_product(F, m, p, v):
    temp = [0] * 5
    for i, a in enumerate(p):
        for j, b in enumerate(v):
            temp[i + j] ^= F.mul[a][b]
    for deg in (4, 3):
        for j in range(3):
            temp[deg - 3 + j] ^= F.mul[temp[deg]][m[j]]
    return tuple(temp[:3])


def branch_coeffs(F, m, h):
    e, b, c = h
    a0 = b ^ F.mul[1 ^ c][m[2]]
    b0 = e ^ F.mul[1 ^ c][m[1]]
    e0 = F.mul[1 ^ c][m[0]]
    return (F.mul[a0][b0] ^ e0,
            F.mul[c][b0] ^ F.mul[b][a0] ^ e,
            F.mul[c][b]), (e0, b0, a0)


def check(field_polynomial):
    F = Field(field_polynomial)
    q = F.q
    k = range(q)
    mul = F.mul
    all_m = [tuple(p) for p in itertools.product(k, repeat=3)
             if all(evaluate(F, p + (1,), a) != 0 for a in k)]
    rng = random.Random(field_polynomial)
    tested_m = rng.sample(all_m, min(3, len(all_m)))
    tally = dict(branch_parameterizations=0, resultant_branches=0, repeated_roots=0,
                 node_coefficient_tests=0, nonzero_secondary_samples=0,
                 normalization_degeneracies=0, equal_scalar_pairs=0)
    for m in tested_m:
        m0, m1, m2 = m
        h0 = (m2, 1, 0)
        for b in k:
            for c in k:
                for e in k:
                    h = (e, b, c)
                    assert ext_product(F, m, h0, h) == (mul[c][m0] ^ mul[m2][e],
                            e ^ mul[c][m1] ^ mul[m2][b], b)
                    coeffs, base = branch_coeffs(F, m, h)
                    for z in k:
                        ac = base[2] ^ mul[c][z]
                        bc = base[1] ^ mul[b][z]
                        ec = base[0] ^ mul[e][z]
                        v = F.sqrt(bc)
                        triple = (ac == v)
                        repeated = evaluate(F, (ec, bc, ac, 1), v) == 0
                        assert repeated == (evaluate(F, coeffs, z) == 0)
                        if repeated:
                            assert triple == (mul[ac][ac] == bc)
                        tally["repeated_roots"] += int(repeated)
                        tally["resultant_branches"] += 1
        for _ in range(min(q**2, 80)):
            p = (rng.randrange(q), rng.randrange(q), 1)
            eta = tuple(rng.randrange(q) for _ in range(3))
            if eta == (0, 0, 0):
                continue
            h = ext_product(F, m, eta, p)
            _, base = branch_coeffs(F, m, h)
            for z in k:
                Xz = (z, 1, 0)
                # Reduce the monic cubic g modulo m.
                gmod = tuple(base[i] ^ mul[h[i]][z] ^ m[i] for i in range(3))
                assert gmod == ext_product(F, m, eta, ext_product(F, m, Xz, p))
                tally["branch_parameterizations"] += 1
        constant = mul[m2][m1] ^ m0
        assert constant != 0
        for C in range(1, q):
            for T in k:
                if T == m1:
                    continue
                node = (mul[C][T], 0, C)
                for a in range(1, q):
                    primary = tuple(mul[a][x] for x in node)
                    secondary = ext_product(F, m, h0, primary)
                    for sec, h in ((False, primary), (True, secondary)):
                        _, lin, lead = branch_coeffs(F, m, h)[0]
                        assert lead == 0
                        if sec:
                            denom = mul[mul[a][a]][mul[C][T ^ m1]]
                            expected = mul[C][T ^ m1] ^ mul[constant][F.inv[mul[a][T ^ m1]]]
                            tally["nonzero_secondary_samples"] += int(expected != 0)
                        else:
                            denom = mul[mul[a][a]][C]
                            expected = mul[F.inv[a] ^ C][T ^ m1]
                            tally["normalization_degeneracies"] += int(mul[a][C] == 1)
                        assert mul[denom][expected] == lin
                        tally["node_coefficient_tests"] += 1
                    # Equality of same-parameter residues iff (T + m1)^2 = constant.
                    rp = mul[(F.inv[a] ^ C)][T ^ m1]
                    rs = mul[C][T ^ m1] ^ mul[constant][F.inv[mul[a][T ^ m1]]]
                    assert (rp == rs) == (mul[T ^ m1][T ^ m1] == constant)
                    tally["equal_scalar_pairs"] += int(rp == rs)
    return {"q": q, "irreducible_cubics_tested": tested_m, **tally}


if __name__ == "__main__":
    print(json.dumps({"scope": "Finite coefficient and cubic-root checks, not a generic monodromy proof.",
                      "fields": [check(p) for p in (0b111, 0b1011, 0b10011)]},
                     sort_keys=True))
