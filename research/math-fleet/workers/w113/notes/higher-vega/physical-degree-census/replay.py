"""Rebuild the support census, degree polytopes, physical prices and subthreshold margins."""
import hashlib
import itertools
import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from physical_degree import capacities, degree_prism, distance_constants, graph, physical_bound

HERE = Path(__file__).resolve().parent
NOTES = HERE.parent


def read_pinned(path, expected):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected
    return json.loads(data)


def hash_rows(rows):
    data = ''.join(' '.join(map(str,row))+'\n' for row in rows).encode()
    return hashlib.sha256(data).hexdigest()


def cycle_map_exists(adj):
    n = len(adj)
    assign = [-1]*n
    def extend():
        if all(j >= 0 for j in assign):
            return True
        choices = []
        for i in range(n):
            if assign[i] >= 0:
                continue
            allowed = [c for c in range(5) if all(assign[k] < 0 or not(adj[i] >> k & 1) or
                       (assign[k]-c) % 5 in (1,4) for k in range(n))]
            choices.append((len(allowed), -adj[i].bit_count(), i, allowed))
        _,_,i,allowed = min(choices)
        for c in allowed:
            assign[i] = c
            if extend():
                return True
        assign[i] = -1
        return False
    assign[max(range(n),key=lambda i:adj[i].bit_count())] = 0
    return extend()


def check_map(data, mask, phi, host):
    sites = [i for i in range(16) if mask >> i & 1]
    assert len(phi) == 16 and all(0 <= phi[i] < len(host) for i in sites)
    for i in sites:
        for j in sites:
            if data[i] >> j & 1:
                assert host[phi[i]] >> phi[j] & 1


def main():
    stock = read_pinned(NOTES/'vega16-support-certificates.json',
                        '4ab15c28b16aca4b5c4ae9c2e2a483360522abaea0a9114ec0dbd32df187df52')
    bispo = read_pinned(NOTES/'bispo-domains/bispo-domains.json',
                        'a64604599d272f4a94eed2faa58c997758db1516b8e8ca6496882943673e10ae')
    adj = graph(65535)
    assert adj == stock['source_rows'] and sum(x.bit_count() for x in adj) == 82
    a4 = [sum(1 << j for j in range(11) if 4 <= (j-i)%11 <= 7) for i in range(11)]
    rigid_domains = []
    for key,host in [('maps_to_Vega13',stock['host_Vega13_rows']),('maps_to_Andrasfai_F4',a4)]:
        for m,phi in stock[key].items():
            check_map(adj,int(m),phi,host)
            rigid_domains.append(int(m))
    weak_domains = list(rigid_domains)
    for row in bispo['bispo_domains']:
        check_map(adj,row['mask'],row['image'],graph(16383))
        weak_domains.append(row['mask'])
    outside = [m for m in range(65536) if not any(m & ~h == 0 for h in rigid_domains)]
    bispo_only = {m for m in outside if any(m & ~h == 0 for h in weak_domains)}
    assert len(outside) == 116 and len(bispo_only) == 8
    refl = [5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]
    swap = [0,1,2,3,4,5,6,7,11,12,13,8,9,10,15,14]
    group = [list(range(16)), refl, swap, [swap[i] for i in refl]]
    for p in group:
        assert sorted(p) == list(range(16))
        assert all((adj[i] >> j & 1) == (adj[p[i]] >> p[j] & 1) for i,j in itertools.product(range(16),repeat=2))
    orbit = lambda m: {sum(((m>>i)&1) << p[i] for i in range(16)) for p in group}
    roots = sorted({min(orbit(m)) for m in outside})
    base = json.loads((HERE/'degree-third.json').read_bytes())
    variation = json.loads((HERE/'degree-variation.json').read_bytes())
    assert base['degree'] == [1,3] and variation['lower_prism_level'] == [333,1000]
    assert {int(k) for k in base['roots']} == set(roots) == {int(k) for k in variation['roots']}
    weak_loss, rigid_loss = F(*variation['weak_degree_loss']), F(*variation['rigid_degree_loss'])
    assert weak_loss == F(1,150000) and rigid_loss == F(1,2000000)
    counts = Counter()
    margins = {'weak':F(1), 'rigid':F(1)}
    for m in roots:
        old = base['roots'][str(m)]
        new = variation['roots'][str(m)]
        A = graph(m)
        W = capacities(m,1,3)
        assert len(W) == old['vertices'] and hash_rows([(len(W),len(A)),A,*W]) == old['hash']
        P = degree_prism(m)
        assert len(P) == new['vertices'] and hash_rows([(len(P),len(A)+1),*P]) == new['hash']
        slope = distance_constants(W,P)
        assert str(slope) == new['slope']
        counts['representatives'] += 1
        counts['closed_vertices'] += len(W)
        counts['prism_vertices'] += len(P)
        if not W:
            counts['empty_at_one_third'] += 1
            continue
        pos = all(any(v[i] > 0 for v in W) for i in range(len(A)))
        above = pos and all(any(3*sum(x for j,x in enumerate(v) if s>>j&1)>sum(v) for v in W) for s in A)
        assert pos == old['positive_possible'] and above == old['strict_degree_possible']
        counts['full_positive_at_one_third'] += int(pos)
        counts['full_positive_above_one_third'] += int(above)
        method = old['method']
        if method == 'ordered-host inverse':
            assert orbit(m) <= bispo_only and not cycle_map_exists(A)
            bound = F(1999,2000)
        else:
            assert orbit(m).isdisjoint(bispo_only)
            if method == 'independence':
                assert old['cap'] == [41,100]
                C = capacities(m,1,3,old['cap'])
                assert len(C) == old['cap_vertices'] and hash_rows([(len(C),len(A)),A,*C]) == old['cap_hash']
                # At alpha >= 41/100 use the independent-set bound beta <= alpha (1/2-alpha)/2.
                bound = F(369,400)
            else:
                assert method == 'lottery'
                C = W
                bound = F(0)
            if C:
                q = old['policy']
                checked = physical_bound(C,A,q['rules'],q['squares'])
                assert checked == F(q['relative_bound'])
                bound = max(bound, checked)
                counts['mixed_entries'] += len(C)*(len(C)+1)//2
        assert bound == F(old['relative_bound']) and bound < 1
        for label,loss in [('weak',weak_loss),('rigid',rigid_loss)]:
            if label == 'weak' and method == 'ordered-host inverse':
                continue
            slack = F(1,50)-bound/50-slope*loss/2
            assert slack > 0
            margins[label] = min(margins[label],slack)
    print(json.dumps({'rigid_unconditional':65536-len(outside),'unrestricted_bispo_only':len(bispo_only),
                      'residual_masks':len(outside),'counts':dict(counts),
                      'minimum_strict_margins':{k:str(v) for k,v in margins.items()}},sort_keys=True))


if __name__ == '__main__':
    main()
