"""Replay the immutable atlas and the rounded-degree selector losses."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys

from verify_rounded_six_landmark import comp


def variation_budget(r):
    peak = F(0)
    for zero in range(r + 1):
        for q in comp(2 * (r - zero), 12):
            e, o, a, b = [q[3*i:3*i+3] for i in range(4)]
            eta = [e[i] - o[i] - a[i] + b[i] for i in range(3)]
            imbalance = F(sum(eta), 2)
            outside = zero + sum(a) + sum(b)
            core = [F(e[i] + o[i] - a[i] - b[i], 2) - F(r, 3) for i in range(3)]
            change = outside + sum(abs(imbalance - y) for y in eta) + sum(map(abs, core))
            peak = max(peak, change / 2)
    return peak / r


def check_atlas(folder):
    sys.path.insert(0, str(folder.resolve()))
    from verify_one_active import replay, check_domain, volume6
    p = folder / "one-active-uniform-gap.json"
    raw = p.read_bytes()
    assert sha256(raw).hexdigest() == "36ea0163ce65e7d5908095975cea4d7ad7390bad7b1f5c8e5279b9db2511a0b4"
    cert = json.loads(raw)
    receipt = replay(cert)
    published = json.loads((folder / "one-active-uniform-gap-replay.json").read_text())
    assert published == dict(receipt, certificate_sha256=sha256(raw).hexdigest())
    roots, volume = check_domain(cert)
    volumes = Counter()
    counts = Counter()
    controls = []
    # Each slope alpha works in an upper bound B_leaf + alpha*r/n.
    tv = max(variation_budget(r) for r in (1, 2))
    b = F(1, 3) + tv
    for D, simplex in zip(cert['roots'], roots):
        splits = {name:(a,b) for name,a,b in D['splits']}
        leaves = dict(D['leaves'])
        def visit(path, s):
            if path in splits:
                a,c = splits[path]
                m = tuple((x+y)/2 for x,y in zip(s[a],s[c]))
                l=s.copy(); h=s.copy(); l[a]=m; h[c]=m
                visit(path+'0',l); visit(path+'1',h)
                return
            leaf = leaves[path]
            name = leaf if isinstance(leaf,str) else 'mixture'
            counts[name] += 1
            volumes[name] += volume6(s)
            if name == 'chart':
                return
            J = [(u+v)/6 for T,u,v in s]
            gap = [(u-v)/6 for T,u,v in s]
            R = [F(1,2)-(T+u+v)/6 for T,u,v in s]
            if name == 'complement':
                B = F(1,36) - min(J)/12 - min(gap)**2/2
                slope=tv/2+b*(F(1,3)-min(J))
            elif name == 'passive':
                B=max(J)/12
                slope=tv/2
            elif name == 'endpoint':
                cheap=max(0,min(*R,*(F(1,6)-T/6-(u-v)/12 for T,u,v in s)))
                short=max(0,max((T-(u+v)/2)/6 for T,u,v in s))
                B=max(u/6 for T,u,v in s)*max(R)-min(gap)*cheap+max(R)*short
                slope = tv/2+2*b*max(x+y for x,y in zip(R,gap))
            else:
                B = F(receipt['upper_bounds'][name]['exact'])
                slope=tv/2
            assert B < F(1,50)
            controls.append((name, slope/(F(1,50)-B)))
        visit('',simplex)
    assert sum(volumes.values())==volume and dict(counts)==receipt['counts']
    include=sorted({name for name,_ in controls})
    max_ratio = {name: max(r for nm,r in controls if nm==name) for name in include}
    cutoffs = {name: int(v)+1 for name,v in max_ratio.items()}
    assert sum(counts[k] for k in include)==238
    return {'source_sha256':sha256(raw).hexdigest(),'total_tetrahedra':sum(counts.values()),
        'rounded_strata':{k:{'tetrahedra':counts[k],'relative_domain_volume':str(volumes[k]/volume),
                'sufficient_n_over_r':cutoffs[k],'strict_ratio_threshold':str(max_ratio[k]),
                'requires_normal_endpoint_neighbor':False} for k in include},
        'unconditional_tetrahedra':sum(counts[k] for k in include),
        'unconditional_domain_volume':str(sum(volumes[k] for k in include)/volume),
        'untreated_chart_tetrahedra':counts['chart'],'minimum_degree_loss_per_r_over_n':str(b),
        'worst_total_variation_per_r_over_n':str(tv),
        'all_included_sufficient_n_over_r':max(cutoffs.values())}


if __name__=='__main__':
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('one-active-certificate')
    print(json.dumps(check_atlas(folder),indent=2,sort_keys=True))
