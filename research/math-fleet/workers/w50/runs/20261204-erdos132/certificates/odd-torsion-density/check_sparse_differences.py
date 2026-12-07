"""Exact finite abelian-group replay of the marked chord lower bounds."""
import json
from math import gcd

def endpoint(j, labels):
    g = 1
    while 1 + (g - 1) * (4 * g + 1) < labels:
        g += 1
    den = 2*j + 8*(g-1)
    return {'representatives': g, 'last_population': 2*((j*j*g + den-1)//den)-3}

def check():
    rows = []
    for q in range(3, 22, 2):
        allsites = (1<<q)-1
        prime = all(q % d for d in range(2, q))
        primitive = dense = sharp = 0
        for mask in range(1, allsites+1):
            delta = 0
            sites = [i for i in range(q) if (mask>>i)&1]
            for i in sites:
                delta |= (mask>>i) | ((mask<<(q-i)) & allsites)
            j = len(sites)
            nd = delta.bit_count()
            assert (nd-1)%2 == 0 and nd >= j
            h = q
            for i in sites:
                h = gcd(h, i-sites[0])
            if h == 1:
                primitive += 1
                assert 2*nd >= min(2*q,3*j)
                if 2*nd == 3*j and nd < q:
                    sharp += 1
            if prime:
                assert nd >= min(q, 2*j-1)
            if 2*j > q:
                dense += 1
                assert nd == q
        rows.append({'q':q,'all_nonempty_subsets':allsites,'spanning_subsets':primitive,
                     'over_half':dense,'sparse_three_halves_equalities':sharp})
    tests = []
    for j in (22,23,56,101,1009):
        tests.append({'j':j, 'unrestricted_old_subset':endpoint(j,j//2),
                      'prime_order_at_least_2j_minus_1_or_transcendental_rotation':endpoint(j,j-1)})
    return {'group_replays':rows,'total_nonempty_subsets':sum(r['all_nonempty_subsets'] for r in rows),
            'two_rare_endpoints':tests}

if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True, indent=2))
