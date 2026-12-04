"""Freeze exact Q4 and residual-uniqueness certificates for the checkpoint."""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from check_direction_witnesses import summary, optimize
from verify_direction_witnesses import replay_direction, graph_check
from verify_direction_flow_certificate import verify

ROOT = Path(__file__).resolve().parent


def residual_forcing(n, edges, result):
    verify(n, edges, result)
    i = result['direction']
    bit = 1 << i
    sites = [v for v in range(1 << n) if not v & bit]
    index = {v: k for k, v in enumerate(sites)}
    degrees = Counter()
    multi = Counter()
    for a, b in edges:
        if a ^ b == bit:
            continue
        degrees[a] += 1
        degrees[b] += 1
        multi[tuple(sorted((a & ~bit, b & ~bit)))] += 1
    weights = {v: degrees[v]+degrees[v|bit]+1 for v in sites}
    gain = {v: result['B']-weights[v] for v in sites}
    total = sum(gain.values())
    source, sink = len(sites), len(sites)+1
    caps = {}
    for v in sites:
        if v.bit_count() % 2 == 0:
            caps[source, index[v]] = gain[v]
        else:
            caps[index[v], sink] = gain[v]
    for (a, b), count in multi.items():
        if count != 2:
            continue
        if a.bit_count() % 2:
            a, b = b, a
        caps[index[a], index[b]] = total+1
    flows = {(a, b): f for a, b, cap, f in result['flow_certificate']}
    residual = [set() for _ in range(len(sites)+2)]
    reverse = [set() for _ in residual]
    for (a, b), cap in caps.items():
        amount = flows.get((a, b), 0)
        if cap > amount:
            residual[a].add(b)
            reverse[b].add(a)
        if amount:
            residual[b].add(a)
            reverse[a].add(b)
    def reach(v, graph):
        seen = {v}
        todo = [v]
        while todo:
            a = todo.pop()
            for b in graph[a]-seen:
                seen.add(b)
                todo.append(b)
        return seen
    must_source = reach(source, residual)
    must_sink = reach(sink, reverse)
    assert not must_source & must_sink
    optional = set(range(len(sites)))-must_source-must_sink
    assert not optional
    return {'direction': i, 'unique_lexicographic_completion': True,
            'source_forced_sites': [v for v in sites if index[v] in must_source],
            'sink_forced_sites': [v for v in sites if index[v] in must_sink],
            'optional_sites': []}


if __name__ == '__main__':
    links = {(0, 2), (0, 4), (1, 3), (1, 5)}
    F0 = links | {(2, 6), (5, 7), (2, 3), (6, 7)}
    F1 = links | {(4, 6), (3, 7), (4, 5)}
    edges = F0 | {(a+8, b+8) for a, b in F1} | {(x, x+8) for x in range(2, 8)}
    graph_check(4, sorted(edges))
    opt = optimize(4, edges, 3)
    dual = replay_direction(4, edges, opt)
    all_maximum = []
    alpha = 0
    for mask in range(256):
        if any((mask >> a) & 1 and (mask >> b) & 1 for a, b in links):
            continue
        size = mask.bit_count()
        if size > alpha:
            alpha = size
            all_maximum = [mask]
        elif size == alpha:
            all_maximum.append(mask)
    assert all_maximum == [252] and alpha == 6
    d = [0]*16
    for a, b in edges:
        d[a] += 1
        d[b] += 1
    Q = sum((2*int((x, x+8) in edges)-1)*(d[x]+d[x+8]-2*int((x, x+8) in edges)+1-4)
            for x in range(8))
    assert Q == 2
    q4 = {'status': 'PASS', 'summary': summary(4, edges), 'edges': sorted(edges),
          'direction': 3, 'link_edges': sorted(links), 'both_missing_edges': [[0, 1]],
          'unique_maximum_sites': list(range(2, 8)), 'centered_directional_term': Q,
          'exact_optimum': opt, 'independent_certificate': dual,
          'scope': 'One-direction lex-optimal counterexample to individual directional nonpositivity.'}
    (ROOT/'q4-directional-positive-term.json').write_text(json.dumps(q4, indent=2)+'\n')

    source = ROOT.parent/'overlap'/'q8-683'/'reference-q8-682.json'
    raw = json.loads(source.read_text())
    edges8 = {tuple(sorted(e)) for e in raw['edges']}
    packet_path = ROOT/'q8-reference-direction-checks.json'
    packet = json.loads(packet_path.read_text())
    assert hashlib.sha256(source.read_bytes()).hexdigest() == packet['source_sha256']
    forcing = [residual_forcing(8, edges8, row['optimum']) for row in packet['directions']]
    assert all({tuple(e) for e in row['replacement_edges']} == edges8 for row in packet['directions'])
    receipt = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'Exact residual-network uniqueness of all eight Q8 reference direction optima.',
               'source_sha256': packet['source_sha256'],
               'flow_packet_sha256': hashlib.sha256(packet_path.read_bytes()).hexdigest(),
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'directions': forcing}
    (ROOT/'q8-direction-uniqueness-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print('PASS: explicit Q4 counterexample and eight unique Q8 direction completions.')
