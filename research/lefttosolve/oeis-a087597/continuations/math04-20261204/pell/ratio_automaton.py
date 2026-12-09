"""Finite decimal transducer for b²m = a²D(m) + (a²-b²)/8, with gcd(a,b)=1 odd."""
import argparse
import json
from collections import defaultdict, deque, Counter
from math import gcd


def productive_automaton(a, b):
    A, B, C = b*b, a*a, (a*a-b*b)//8
    assert a > b > 0 and a%2 == b%2 == 1 and gcd(a,b)==1
    starts = {(digit,C) for digit in range(10)}
    queue = deque(starts)
    seen = set(starts)
    succ, pred = defaultdict(list), defaultdict(list)
    while queue:
        digit, carry = state = queue.popleft()
        for nextdigit in range(10):
            value = carry + B*abs(digit-nextdigit) - A*digit
            if value%10:
                continue
            nxt = nextdigit, value//10
            assert -A <= nxt[1] <= B
            succ[state].append(nxt)
            pred[nxt].append(state)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    finals = {(digit,A*digit) for digit in range(1,10)} & seen
    good = set(finals)
    queue = deque(finals)
    while queue:
        for prev in pred[queue.popleft()]:
            if prev not in good:
                good.add(prev)
                queue.append(prev)
    return (starts & good, finals, {s: [t for t in succ[s] if t in good] for s in good})


def scc_summary(graph):
    # Iterative Kosaraju traversal, retaining every singleton.
    finished = []
    seen = set()
    for s in graph:
        if s in seen:
            continue
        stack = [(s,0)]
        seen.add(s)
        while stack:
            cur,i = stack[-1]
            if i == len(graph[cur]):
                finished.append(cur)
                stack.pop()
            else:
                nxt = graph[cur][i]
                stack[-1] = cur,i+1
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append((nxt,0))
    pred = defaultdict(list)
    for s,neigh in graph.items():
        for t in neigh:
            pred[t].append(s)
    comp = {}
    sizes = []
    for s in reversed(finished):
        if s in comp:
            continue
        idx = len(sizes)
        sizes.append(0)
        comp[s] = idx
        stack = [s]
        while stack:
            cur = stack.pop()
            sizes[idx] += 1
            for prev in pred[cur]:
                if prev not in comp:
                    comp[prev] = idx
                    stack.append(prev)
    edges = Counter()
    for s,neigh in graph.items():
        edges[comp[s]] += sum(comp[s] == comp[t] for t in neigh)
    cyclic = {i for i,v in edges.items() if v>=sizes[i]}
    branching = [i for i in cyclic if edges[i]>sizes[i]]
    # SCCs numbered in forward topological order by the algorithm.
    longest = [int(i in cyclic) for i in range(len(sizes))]
    cross = [set() for _ in sizes]
    for s,neigh in graph.items():
        for t in neigh:
            k,l = comp[s],comp[t]
            if k!=l:
                assert k<l
                cross[k].add(l)
    for k,neigh in enumerate(cross):
        for l in neigh:
            longest[l] = max(longest[l],longest[k]+int(l in cyclic))
    return {'cyclic_sizes':sorted(sizes[i] for i in cyclic),
            'branching_components':len(branching),'max_cyclic_chain':max(longest,default=0)}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('upper', type=int)
    args=parser.parse_args()
    results=[]
    for a in range(3,args.upper+1,2):
        for b in range(1,a,2):
            if gcd(a,b)==1:
                starts,finals,graph=productive_automaton(a,b)
                results.append({'a':a,'b':b,'productive_states':len(graph),
                                'productive_starts':len(starts),'reachable_accepting':len(finals),
                                **scc_summary(graph)})
    print(json.dumps(results,separators=(',',':')))
