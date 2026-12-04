"""Localize directional pressure to sites forced by cardinality alone."""

from hashlib import sha256
import json
from pathlib import Path
import platform


def low_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independence_number(allowed, even_mask, adj):
    """Kőnig: independence number = number of sites minus maximum matching."""
    match = {}

    def augment(u, seen):
        for v in low_bits(adj[u] & allowed):
            if v in seen:
                continue
            seen.add(v)
            if v not in match or augment(match[v], seen):
                match[v] = u
                return True
        return False

    for u in low_bits(allowed & even_mask):
        augment(u, set())
    return allowed.bit_count() - len(match)


def check_file(path):
    raw = path.read_bytes()
    a = json.loads(raw)
    n = a.get('n') or a['summary']['n']
    edges = {tuple(sorted(edge)) for edge in a['edges']}
    degrees = [0] * (1 << n)
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1

    def retained(u, v):
        return tuple(sorted((u, v))) in edges

    rows = []
    for i in range(n):
        sites = [v for v in range(1 << n) if not v & (1 << i)]
        index = {v: t for t, v in enumerate(sites)}
        m = len(sites)
        universe = (1 << m) - 1
        even = sum(1 << t for t, v in enumerate(sites) if v.bit_count() % 2 == 0)
        chosen = sum(1 << t for t, v in enumerate(sites) if retained(v, v ^ (1 << i)))
        w = [degrees[v] + degrees[v ^ (1 << i)] + 1 - 2 * ((chosen >> t) & 1)
             for t, v in enumerate(sites)]
        adj = [0] * m
        for t, v in enumerate(sites):
            for j in range(n):
                if j == i:
                    continue
                u = v ^ (1 << j)
                if retained(u, v) and retained(u ^ (1 << i), v ^ (1 << i)):
                    adj[t] |= 1 << index[u]
        assert all(not adj[t] & chosen for t in low_bits(chosen))
        opt = independence_number(universe, even, adj)
        assert chosen.bit_count() == opt, 'Graph not direction-cardinality optimal'
        forced = optional = 0
        for t in range(m):
            site = 1 << t
            if chosen & site:
                alt = independence_number(universe ^ site, even, adj)
            else:
                alt = 1 + independence_number(universe & ~(site | adj[t]), even, adj)
            assert alt <= opt
            if alt == opt:
                optional |= site
            else:
                forced |= site
        assert forced | optional == universe and forced & optional == 0

        def pressure(mask):
            return sum((1 if chosen & (1 << t) else -1) * (w[t] - n) for t in low_bits(mask))

        comps = []
        left = optional
        while left:
            seed = left & -left
            comp, frontier = seed, seed
            while frontier:
                t = (frontier & -frontier).bit_length() - 1
                frontier ^= 1 << t
                new = adj[t] & optional & ~comp
                comp |= new
                frontier |= new
            left &= ~comp
            ec = comp & even
            oc = comp & ~even
            assert ec.bit_count() == oc.bit_count() == (comp & chosen).bit_count()
            old_weight = sum(w[t] for t in low_bits(comp & chosen))
            ew, ow = (sum(w[t] for t in low_bits(mask)) for mask in (ec, oc))
            assert old_weight <= min(ew, ow), 'Graph fails optional parity energy comparison'
            for parity in (ec, oc):
                alt = chosen & ~comp | parity
                assert alt.bit_count() == opt
                assert all(not adj[t] & alt for t in low_bits(alt))
            uc = pressure(comp)
            assert uc <= -abs(ew - ow)
            comps.append({'sites': comp.bit_count(), 'pressure': uc,
                          'parity_weight_gap': abs(ew - ow)})
        qf, qu = pressure(forced), pressure(optional)
        penalty = sum(c['parity_weight_gap'] for c in comps)
        assert pressure(universe) == qf + qu <= qf - penalty
        rows.append({'i': i, 'retained': chosen.bit_count(), 'fixed_sites': forced.bit_count(),
                     'optional_sites': optional.bit_count(), 'Q': pressure(universe),
                     'Q_fixed': qf, 'Q_optional': qu, 'optional_parity_penalty': penalty,
                     'upper_Q': qf - penalty, 'optional_components': comps})
    return {'file': path.name, 'input_sha256': sha256(raw).hexdigest(), 'n': n,
            'edges': len(edges), 'sum_Q': sum(r['Q'] for r in rows),
            'sum_fixed_Q': sum(r['Q_fixed'] for r in rows),
            'sum_optional_Q': sum(r['Q_optional'] for r in rows),
            'sum_optional_parity_penalty': sum(r['optional_parity_penalty'] for r in rows),
            'sum_upper_Q': sum(r['upper_Q'] for r in rows), 'directions': rows}


def main():
    here = Path(__file__).resolve().parent
    inputs = [here / 'joint-flow-milp-q5-positive-Q0.json',
              here / 'direction-normalized-124.json', here / 'direction-normalized-126.json',
              here.parent / 'overlap/q8-683/reference-q8-682.json']
    rows = [check_file(p) for p in inputs]
    print(json.dumps({'status':'PASS','exit_status':0,'python_version':platform.python_version(),
        'command':'python3 w33-research/geodesics/check_forced_direction_pressure.py',
        'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(), 'graphs':rows}, indent=2))


if __name__ == '__main__':
    main()
