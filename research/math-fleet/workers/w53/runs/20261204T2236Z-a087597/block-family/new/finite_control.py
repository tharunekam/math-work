"""Finite controls on the exact decimal and septic binary-layer claims."""
import json
from itertools import product


def square(x):
    result = [0] * (2 * len(x) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(x):
            result[i + j] += a * b
    return result


def coeff(a, i):
    return a[i] if i < len(a) else 0


def bits(value, degree):
    return [0] + [(value >> i) & 1 for i in range(degree)]


def add_weighted(*pieces):
    return [sum(weight * coeff(poly, i) for weight, poly in pieces)
            for i in range(max(len(poly) for _, poly in pieces))]


def digit_control():
    pairs = 0
    for word in range(5, 10000, 5):
        places = [int(c) * 10**j for j, c in enumerate(str(word)[::-1]) if c != "0"]
        for signs in product((-1, 1), repeat=len(places)):
            signed = sum(x*y for x, y in zip(places, signs))
            for zeros in range(4):
                e, b = signed * 10**zeros, word * 10**zeros
                for j in range(zeros + 4):
                    assert (e % 2**j == 0) == (b % 2**j == 0)
                pairs += 1
    return pairs


def septic_control():
    # U mod 2 = W+W², deg W <= 1 and the second binary digit of
    # V vanishes above degree three (the previously proved low phases).
    # Recompute the remaining groups directly with integer convolution.
    results = {}
    for valuation in (5, 6):
        surviving_w = set()
        survivors = 0
        tested = 0
        for w in (0, 1):
            W = [0, w]
            L = [0, w, w]
            for c in range(8):
                C = bits(c, 3)
                for a in range(32):
                    A = bits(a, 5)
                    U = add_weighted((1, L), (2, A), (2**(valuation-2), [0]*7+[1]))
                    U2 = square(U)
                    # Beyond twice deg W both group values are even;
                    # lower unrecorded bits are immaterial modulo four.
                    low = add_weighted((1, W), (2, C))
                    low2 = square(low)
                    if any((coeff(U,i)+2*coeff(U2,i) -
                            5*(coeff(low,i)+coeff(low2,i))) % 4
                           for i in range(2*w+1, 7)):
                        continue
                    for h in range(64):
                        V = add_weighted((1, low), (4, bits(h, 6)))
                        V2 = square(V)
                        tested += 1
                        def match(i):
                            e = coeff(U,i) + 2*coeff(U2,i)
                            b = 5*coeff(V2,i)
                            return (b-e) % 16 == 0 or (b+e) % 16 == 0
                        if all(match(i) for i in range(7, 14)):
                            surviving_w.add(w)
                            survivors += 1
        assert surviving_w == (set() if valuation == 5 else {0})
        results[str(valuation)] = dict(tested=tested, survivors_mod16=survivors,
                                       surviving_w=sorted(surviving_w))
    # When W=0 the first binary digits of U/2 and V/2 coincide.
    # At >=7, U changes by 4J without changing 2U² mod 32.
    # Further changes V -> V+8J' do not change V² mod 32.
    tested = 0
    survivors = 0
    for a in range(8):
        A = bits(a, 3)
        U = add_weighted((2, A), (16, [0]*7+[1]))
        U2 = square(U)
        for h in range(64):
            V = add_weighted((2, A), (4, bits(h, 6)))
            V2 = square(V)
            tested += 1
            if all((coeff(U,i)+2*coeff(U2,i)-5*coeff(V2,i))%32 == 0
                   for i in range(7,14)):
                survivors += 1
    assert survivors == 0
    results["6"].update(tested_mod32=tested, survivors_mod32=survivors)
    return results


if __name__ == "__main__":
    print(json.dumps(dict(digit_examples=digit_control(), septic=septic_control()), indent=2))
