"""Check the endpoint obstruction on every primitive generator in the specified finite fields."""
import json
from math import gcd, isqrt


def field_ops(q, binary_mod):
    if binary_mod:
        def add(x, y):
            return x ^ y

        def mul(x, y):
            result = 0
            while y:
                if y & 1:
                    result ^= x
                x <<= 1
                if x >= q*q:
                    x ^= binary_mod
                y >>= 1
            return result
        return add, add, mul

    squares = {i*i % q for i in range(q)}
    ns = next(i for i in range(2, q) if i not in squares)

    def add(x, y):
        b, a = divmod(x, q)
        d, c = divmod(y, q)
        return (a+c) % q + q*((b+d) % q)

    def sub(x, y):
        b, a = divmod(x, q)
        d, c = divmod(y, q)
        return (a-c) % q + q*((b-d) % q)

    def mul(x, y):
        b, a = divmod(x, q)
        d, c = divmod(y, q)
        return (a*c+b*d*ns) % q + q*((a*d+b*c) % q)
    return add, sub, mul


def check(q, binary_mod=0):
    order = q*q-1
    add, sub, mul = field_ops(q, binary_mod)

    def power(x, k):
        result = 1
        while k:
            if k % 2:
                result = mul(result, x)
            x = mul(x, x)
            k //= 2
        return result

    def trace(x):
        return add(x, power(x, q))

    factors = []
    rem = order
    for p in range(2, isqrt(order)+1):
        if rem % p == 0:
            factors.append(p)
            while rem % p == 0:
                rem //= p
    if rem > 1:
        factors.append(rem)

    total = on_curve = certified = 0
    smallest = example = None
    two = add(1, 1)
    five = add(add(two, two), 1)
    for x in range(1, order+1):
        assert power(x, order) == 1
        if any(power(x, order//p) == 1 for p in factors):
            continue
        total += 1
        y = power(x, q)
        t, n = add(x, y), mul(x, y)
        tt = mul(t, t)
        ttt = mul(tt, t)
        if binary_mod:
            chosen = n == add(add(ttt, tt), 1)
        else:
            chosen = add(mul(x, x), mul(y, y)) == two
        if not chosen:
            continue
        on_curve += 1
        if add(add(sub(ttt, mul(five, mul(n, t))), n), mul(n, n)) == 0:
            continue
        den = sub(mul(y, y), mul(x, x))
        assert den
        z = mul(mul(x, sub(1, mul(x, x))), power(den, order-1))
        assert trace(mul(z, power(x, order-1))) == 1
        assert trace(mul(z, power(x, 2*q-1))) == 1
        assert trace(mul(z, power(x, 5 if binary_mod else 1))) == 1
        marks = []
        phase = 1
        for i in range(order):
            if trace(phase) == 1:
                marks.append(i)
            phase = mul(phase, x)
        assert len(marks) == q
        gaps = [(marks[(i+1) % q]-m) % order-1 for i,m in enumerate(marks)]
        longest = max(gaps)
        assert longest >= 2*q
        certified += 1
        if smallest is None or longest < smallest:
            smallest, example = longest, x
    assert total == sum(gcd(i,order) == 1 for i in range(1,order+1))
    return {"q":q, "primitive":total, "on_curve":on_curve,
            "off_cubic_with_verified_gap":certified, "minimum_longest_gap":smallest,
            "example":example, "binaryMod":binary_mod}


if __name__ == "__main__":
    odd = [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
    binary = [(8,0x43),(16,0x11d),(32,0x409),(64,0x1053)]
    rows = [check(p) for p in odd] + [check(q,h) for q,h in binary]
    print(json.dumps(rows,indent=2))
