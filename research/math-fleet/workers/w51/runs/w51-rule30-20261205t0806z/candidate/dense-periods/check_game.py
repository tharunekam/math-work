"""Replay the two-mode game from the six coordinate updates of Rule 30."""
from pathlib import Path
import argparse
import json
import re

parser = argparse.ArgumentParser()
parser.add_argument('--verify', type=Path, help='directory containing the Lean game and sharpness sources')
args = parser.parse_args()

def phase(i, w):
    if i == 6:
        return 6 if w else 7
    if i == 10:
        return 11 if w else 13
    if i == 12:
        return 12 if w else 13
    return 0 if i == 14 else i + 1

def black(i):
    return i < 7 or i == 13

def advance(i, x, w, z):
    cells = [black(i)] + [bool(x & (1 << k)) for k in range(6)] + [z]
    new = sum((cells[k-1] ^ (cells[k] or cells[k+1])) << (k-1) for k in range(1, 7))
    return phase(i, w) * 64 + new

def charge(i, x, m, b):
    effective = black(i) or bool(x & 1)
    prediction = bool((0x607f if m else 0x3f7f) & (1 << i))
    return int(m != b or effective != prediction)

states = 960
edges = [[advance(u//64, u%64, w, z) for w in (False, True) for z in (False, True)]
         for u in range(states)]
costs = [[charge(u//64, u%64, m, b) for m in (False,True) for b in (False,True)]
         for u in range(states)]
history = [[0] * (2*states)]
while True:
    prev = history[-1]
    cur = []
    for u in range(states):
        for m in (0, 1):
            cur.append(max(min(prev[2*v+b]+costs[u][2*m+b] for b in (0,1)) for v in edges[u]))
    if cur == prev:
        break
    history.append(cur)
    assert len(history) <= 200
full = cur
weights = full
worst = max(min(weights[i:i+2]) for i in range(0,len(weights),2))
root = 275
assert (worst, len(history), max(weights), history[29][2*root:2*root+2],
        history[30][2*root:2*root+2]) == (4,31,5,[4,3],[5,4])
prices = [0]*(2*states)
steps = 0
while True:
    updated = []
    for u in range(states):
        i,x = divmod(u,64)
        observed = black(i) or bool(x & 1)
        for m in (0,1):
            wrong = int(observed != bool((0x607f if m else 0x3f7f)&(1<<i)))
            updated.append(max(min(min(4,prices[2*v+b]+wrong) for b in range(m+1)) for v in edges[u]))
    steps += 1
    if updated == prices:
        break
    prices = updated
    assert steps<100
assert steps == 22 and max(min(prices[2*u:2*u+2]) for u in range(states)) == 3
for u in range(states):
    i,x = divmod(u,64)
    observed = black(i) or bool(x & 1)
    for m in (0,1):
        if prices[2*u+m]>3:
            continue
        wrong = int(observed != bool((0x607f if m else 0x3f7f)&(1<<i)))
        for v in edges[u]:
            b = int(bool(m) and prices[2*v+1]<prices[2*v])
            assert prices[2*v+b]+wrong <= prices[2*u+m]
            assert prices[2*v+b]+b+costs[u][2*m+b] <= prices[2*u+m]+m

choices = 0
for u in range(states):
    for v in edges[u]:
        for m in (0,1):
            assert min(weights[2*v+b]+costs[u][2*m+b] for b in (0,1)) <= weights[2*u+m]
            choices += 1

nodes = []
cached = {}
def force(u, m, h, k):
    if k == 0:
        return None
    key = (u,m,h,k)
    if key in cached:
        return cached[key]
    for n,v in enumerate(edges[u]):
        if all(history[h-1][2*v+b]+costs[u][2*m+b] >= k for b in (0,1)):
            break
    else:
        raise AssertionError(key)
    children = [force(v,b,h-1,max(0,k-costs[u][2*m+b])) for b in (0,1)]
    index = len(nodes)
    nodes.append((h,u//64,u%64,m,k,n//2,n%2,children))
    cached[key] = index
    return index

roots = [force(root,m,30,4) for m in (0,1)]
assert roots == [73,147] and len(nodes) == 148
ordinary = nodes
nodes = []
cached = {}
block_roots = [force(5, m, 21, 2) for m in (0, 1)]
assert block_roots == [21, 63] and len(nodes) == 64
assert history[20][10:12] == [2, 1] and history[21][10:12] == [3, 2]
assert max(min(weights[2*x:2*x+2]) for x in range(64)) == 2
for x in range(64):
    preferred = int(prices[2*x+1] < prices[2*x])
    assert prices[2*x+preferred] <= 1
    assert prices[2*x+preferred]+preferred <= 2
at_start = nodes

if args.verify:
    table = (args.verify/'W51DenseOnline.lean').read_text()
    packed = sum(v << (3*i) for i,v in enumerate(prices))
    assert int(re.search(r'private def weights : Nat := (0x[0-9a-f]+)',table)[1],16) == packed
    source = (args.verify/'W51DenseSharp.lean').read_text()
    truth = ('false','true')
    for prefix, proof in [('node', ordinary), ('blockNode', at_start)]:
        for j, (h, i, x, m, k, w, z, cs) in enumerate(proof):
            branches = [f'zero _ _ _ {truth[b]}' if c is None else f'{prefix}{c}' for b,c in enumerate(cs)]
            assert (f'private theorem {prefix}{j} : forces {h} {i} {x} {truth[m]} {k} :=\n'
                    f'  ⟨{truth[w]},{truth[z]},fun | false => {branches[0]} | true => {branches[1]}⟩') in source
print(json.dumps({'states':states,'checked_control_transitions':choices,'fixed_point_round':31,
    'worst_optimal_initial_cost':worst,'one_switch_readout_budget':3,'capped_monotone_round':steps,'max_cost_for_prescribed_initial_mode':max(weights),
    'sharp_eastern_row':19,'sharp_phase':4,'horizon':30,'values_at_29':[4,3],
    'values_at_30':[5,4],'sharp_certificate_nodes':len(ordinary),
    'beginning_of_block':{'phase':0,'row':5,'combined_budget':2,'wrong_budget':1,'horizon':21,
        'values_at_20':[2,1],'values_at_21':[3,2],'sharp_certificate_nodes':len(at_start)},'root_proved':False},indent=2))
