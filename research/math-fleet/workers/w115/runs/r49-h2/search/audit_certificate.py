"""Replay increasing-prefix certificates without a primality test or generator imports.

The hypotheses checked here are the fixed rational window, the adaptive
forest inequality, and (when requested) the upper bound v2(num) <= a_max.
Every branch omitted inside a checked interval must have a proper divisor.
"""
from collections import Counter
from itertools import combinations
import json, math, sys
from pathlib import Path


def replay(path):
    data = json.loads(Path(path).read_text())
    z = data['z']
    a, upper_a, e = (data[t] for t in ('a_min', 'a_max', 'e_min'))
    lower_num, lower_den = 2*(1<<a)*z**e, (1+(1<<a))*(1+z**e)
    upper_num, upper_den = (2*(1<<upper_a), 1+(1<<upper_a)) if upper_a else (2,1)
    nodes = data['tree']
    assert z == 65537
    divisors = dict(data['factors'])
    assert len(divisors) == len(data['factors'])
    assert all(1 < d < n and n % d == 0 for n, d in divisors.items())
    seen, used = set(), set()
    stats = Counter()

    def visit(key, prefix):
        assert key not in seen and 0 <= key < len(nodes)
        seen.add(key)
        num = math.prod(q+1 for q in prefix)
        den = math.prod(prefix)
        low = prefix[-1] if prefix else 2
        roots = [q for q in prefix if all((p+1) % q for p in prefix)]
        cutoff, children = nodes[key]
        if not cutoff:
            assert not children
            above = (num*upper_den >= den*upper_num)
            beyond_budget = (data['check_budget'] and upper_a and num % (1<<(upper_a+1)) == 0)
            assert above or beyond_budget
            stats['over' if above else 'valuation'] += 1
            return
        assert low <= cutoff
        k=2
        while 2*cutoff > z**k:
            k += 1
        loss = 2*len(roots)+4*k+4
        assert cutoff > loss
        assert num*cutoff*lower_den < den*(cutoff-loss)*lower_num
        allowable = {p for p, _ in children}
        assert len(allowable) == len(children)
        for size in range(len(roots)+1):
            for subset in combinations(roots, size):
                product = math.prod(subset)
                zpower = 1
                while 2*product*zpower <= cutoff+1:
                    y = 2*product*zpower
                    while y <= cutoff+1:
                        x = y-1
                        if low < x and x != z:
                            if x in allowable:
                                allowable.remove(x)
                            else:
                                assert x in divisors, ('uncovered candidate',key,x)
                                used.add(x)
                        y *= 2
                    zpower *= z
        assert not allowable, ('unjustified branch',key,allowable)
        for p,c in children:
            visit(c, prefix+(p,))
        stats['tail'] += 1

    visit(0, ())
    assert seen == set(range(len(nodes)))
    assert used == set(divisors)
    print(Path(path).name, 'prefixes',len(seen),'checked divisors',len(used),dict(stats))


if __name__ == '__main__':
    for path in sys.argv[1:]:
        replay(path)
