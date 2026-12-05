"""Check a projective cap completion bound against the native model's independently constructed extension domain."""
import argparse
import json
from pathlib import Path


def add(a, b):
    out, power = 0, 1
    while a or b:
        out += (a % 3 + b % 3) % 3 * power
        a //= 3
        b //= 3
        power *= 3
    return out


def project(x):
    return min(x, add(x, x))


def check(domain, proof):
    nonzero = sorted(set(proof['fixed_shorts']))
    assert nonzero == sorted(domain['fixed_shorts'])
    new = sorted(domain['possible_new_shorts'])
    assert len(set(new)) == len(new) and 0 not in new
    assert new == sorted(proof['possible_new_shorts'])
    S = set(nonzero)
    assert not S.intersection(new)
    for i, a in enumerate(nonzero):
        assert 0 < a == project(a)
        for b in nonzero[:i]:
            assert project(add(a, b)) not in S and project(add(a, add(b, b))) not in S
    blocks = proof['pairwise_incompatible_classes']
    assert sorted(p for row in blocks for p in row) == new
    count = 0
    for row in blocks:
        assert row
        for i, a in enumerate(row):
            assert 0 < a == project(a)
            for b in row[:i]:
                assert project(add(a, b)) in S or project(add(a, add(b, b))) in S
                count += 1
    assert proof['cap_size_upper_bound'] == len(S) + len(blocks)
    return {'fixed_shorts':len(S),'possible_new_shorts':len(new),'partition_classes':len(blocks),'checked_pairwise_incompatibilities':count,'cap_size_upper_bound':len(S)+len(blocks)}



def replay(domain, proof):
    fixed = set(domain['fixed_shorts'])
    available = domain['possible_new_shorts']
    assert len(available) == len(set(available))
    N = {x:set() for x in available}
    for i,x in enumerate(available):
        for y in available[:i]:
            if project(add(x,y)) in fixed or project(add(x,add(y,y))) in fixed:
                N[x].add(y)
                N[y].add(x)
    order = sorted(available,key=lambda x:(-len(N[x]),available.index(x)))
    def cover(points, forward):
        blocks = []
        for x in (order if forward else reversed(order)):
            if x not in points: continue
            options = [b for b in blocks if all(y in N[x] for y in b)]
            if options:
                max(options,key=len).append(x)
            else:
                blocks.append([x])
        return len(blocks)
    nodes, leaves = 0, 0
    def verify(tree,points,need):
        nonlocal nodes,leaves
        assert need > 0
        nodes += 1
        if tree == 0:
            assert min(len(points),cover(points,True),cover(points,False)) < need
            leaves += 1
            return
        assert isinstance(tree,list) and len(tree)==3
        v,yes,no=tree
        assert v in points
        remaining=points-{v}
        verify(yes,remaining-N[v],need-1)
        verify(no,remaining,need)
    goal=proof['trial_total_cap_size']
    assert proof['decided'] and proof['proved_upper']==goal-1
    verify(proof['proof_tree'],set(available),goal-len(fixed))
    assert (nodes,leaves)==(proof['nodes'],proof['closed_leaves'])
    return {'independent_verification':True,'fixed_shorts':len(fixed),'possible_new_shorts':len(available),'cap_size_at_most':goal-1,'branch_nodes':nodes-leaves,'contradiction_leaves':leaves}

if __name__=='__main__':
    p=argparse.ArgumentParser(description='Replay a signed-host cap upper bound by checking all branch decisions and all clique-cover leaves.')
    p.add_argument('pack',type=Path)
    p.add_argument('proof',type=Path)
    args=p.parse_args()
    print(json.dumps(replay(json.loads(args.pack.read_bytes())['best'], json.loads(args.proof.read_bytes())),sort_keys=True))
