"""Check the multiplicative Sidon law for squared odd-polygon chords in Z[x]/Phi_q."""
import json
from collections import Counter

def divide_monic(a, b):
    a = list(a)
    out = [0] * (len(a) - len(b) + 1)
    for k in reversed(range(len(out))):
        out[k] = a[k + len(b) - 1]
        for i, v in enumerate(b):
            a[k + i] -= out[k] * v
    assert not any(a)
    return out

def run(limit):
    factors = {}
    orders = []
    for q in range(1, limit + 1):
        phi = [-1] + [0] * (q - 1) + [1]
        for d in range(1, q):
            if q % d == 0:
                phi = divide_monic(phi, factors[d])
        factors[q] = phi
        if q < 3 or q % 2 == 0:
            continue
        degree = len(phi) - 1
        x = [1] + [0] * (degree - 1)
        powers = []
        for _ in range(q):
            powers.append(x)
            x = [a - x[-1] * b for a, b in zip([0] + x[:-1], phi[:-1])]
        assert x == powers[0]
        products = set()
        m = (q - 1) // 2
        for i in range(1, m + 1):
            for j in range(i, m + 1):
                # (2-x^i-x^(-i))(2-x^j-x^(-j))
                terms = Counter({0: 4})
                for k in (i, -i, j, -j):
                    terms[k % q] -= 2
                for k in (i+j, i-j, -i+j, -i-j):
                    terms[k % q] += 1
                key = tuple(sum(c * powers[k][h] for k, c in terms.items()) for h in range(degree))
                assert key not in products, (q, i, j)
                products.add(key)
        assert len(products) == m * (m + 1) // 2
        orders.append({'q': q, 'chords': m, 'unordered_products': len(products),
                       'distinct_nonidentity_ordered_ratios': m * (m - 1)})
    return {'method': 'exact integer cyclotomic reduction', 'orders': orders,
            'unordered_products': sum(r['unordered_products'] for r in orders),
            'distinct_nonidentity_ordered_ratios_summed_by_order':
                sum(r['distinct_nonidentity_ordered_ratios'] for r in orders)}

if __name__ == '__main__':
    print(json.dumps(run(151), sort_keys=True, indent=2))
