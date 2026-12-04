"""Exhaustive closure certificate with every possible height choice.

This does not use either solver's greedy maximum-height rule. The state and
semantics are explicit; a certificate is a finite successor-closed set with
the initial state but without the terminal state.
"""
from collections import deque
import json
from pathlib import Path


def transitions(state, profiles, height):
    clocks = state[:3]
    counts = []
    complete = []
    for p in range(3):
        x, y = profiles[p]
        counts.append(((clocks[p]+1)//2, clocks[p]//2))
        complete.append(len(x)+len(y)+2)
    assert all(len(x) == len(y)+1 for x,y in profiles)
    c_done = clocks[1] == complete[1] and clocks[2] == complete[2]
    endpoints = ((0,1), (0,2), (1,2))
    owners = []
    for p,(a,b) in enumerate(endpoints):
        if clocks[p] < complete[p]:
            owners.append(a if clocks[p]%2 == 0 else b)
        else:
            owners.append(a if b == 2 and c_done else b)
    for vertex in range(3):
        incident = [(p, side) for p,ab in enumerate(endpoints)
                    for side in (0,1) if ab[side] == vertex]
        if any(owners[p] != vertex for p,_ in incident):
            continue
        begun = any(counts[p][side] for p,side in incident)
        for gap in (range(1,height+1) if begun else (0,)):
            m = list(state[3:])
            possible = True
            for local,(p,side) in enumerate(incident):
                n = counts[p][side]
                target = profiles[p][side]
                if 0<n<=len(target):
                    m[2*vertex+local] = max(m[2*vertex+local], gap)
                    if m[2*vertex+local] > target[n-1]:
                        possible = False
            if not possible:
                continue
            for selection in ((0,), (1,), (0,1)):
                after = list(clocks)
                after_m = m[:]
                good = True
                for local in selection:
                    p,side = incident[local]
                    n = counts[p][side]
                    if clocks[p] == complete[p] or clocks[p]%2 != side:
                        good = False
                        break
                    if n and after_m[2*vertex+local] != profiles[p][side][n-1]:
                        good = False
                        break
                    after[p] += 1
                    after_m[2*vertex+local] = 0
                if good:
                    yield tuple(after+after_m)


def generate(profiles, height):
    initial = (0,)*9
    reached = {initial}
    queue = deque([initial])
    while queue:
        state = queue.popleft()
        for nxt in transitions(state, profiles, height):
            if nxt not in reached:
                reached.add(nxt)
                queue.append(nxt)
    return sorted(reached)


def check(data):
    states = {tuple(s) for s in data['states']}
    profiles, height = data['profiles'], data['height']
    ends = tuple(len(x)+len(y)+2 for x,y in profiles)
    assert (0,)*9 in states
    assert all(s[:3] != ends for s in states), 'terminal state is reachable'
    checked_transitions = 0
    for state in states:
        for nxt in transitions(state, profiles, height):
            assert nxt in states, ('missing successor',state,nxt)
            checked_transitions += 1
    return {'status':'CLOSED_WITHOUT_TERMINAL', 'states':len(states),
            'transitions_checked':checked_transitions,
            'max_cut_progress':max(sum(s[:3]) for s in states),
            'terminal_cut_progress':sum(ends)}


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('path')
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    path=Path(args.path)
    if args.generate:
        x=[1,2,3,2,1]
        a=[1,1,1,1]
        b=[2,1,1,2]
        profiles=[[x,a],[x,b],[x,a]]
        data={'height':3,'profiles':profiles,'states':generate(profiles,3)}
        data['receipt']=check(data)
        path.write_text(json.dumps(data,indent=2)+'\n')
    data=json.loads(path.read_text())
    print(json.dumps(check(data)))
