"""Classify infinite families of rational-slope rays by their recurrent components."""
from collections import Counter, deque
from fractions import Fraction
from math import gcd
from endpoint_graph import live_graph


def decompose(r):
    starts, edges = live_graph(r)
    if not edges:
        return 'no-ray', 0
    rev = {s: [] for s in edges}
    for s, children in edges.items():
        for child in children:
            rev[child].append(s)
    seen = set()
    post = []
    for start in edges:
        if start in seen:
            continue
        todo = [(start, 0)]
        seen.add(start)
        while todo:
            s, i = todo[-1]
            if i == len(edges[s]):
                post.append(s)
                todo.pop()
            else:
                t = edges[s][i]
                todo[-1] = (s, i+1)
                if t not in seen:
                    seen.add(t)
                    todo.append((t, 0))
    comp = {}
    group = []
    for start in reversed(post):
        if start in comp:
            continue
        g = len(group)
        members = []
        comp[start] = g
        todo = [start]
        while todo:
            s = todo.pop()
            members.append(s)
            for t in rev[s]:
                if t not in comp:
                    comp[t] = g
                    todo.append(t)
        group.append(members)
    dag = [set() for _ in group]
    cyclic = [False]*len(group)
    for s, children in edges.items():
        g = comp[s]
        inner = 0
        for t in children:
            if comp[t] == g:
                cyclic[g] = True
                inner += 1
            else:
                dag[g].add(comp[t])
        if inner >= 2:
            return 'continuum', None
    # Kosaraju gives components in a topological order. Count the largest
    # number of cycles on a ray, including the final mandatory periodic cycle.
    longest = [0]*len(group)
    for i in range(len(group)-1,-1,-1):
        assert all(j > i for j in dag[i])
        longest[i] = int(cyclic[i]) + max((longest[j] for j in dag[i]), default=0)
    loops = max(longest[comp[s]] for s in starts if s in comp)-1
    return 'simple-cycle-rays', loops


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('cap',type=int)
    args=parser.parse_args()
    table=Counter()
    countable={}
    for d in range(2,args.cap+1):
        for n in range(1,d):
            if gcd(n,d)!=1 or 70*n*n>33*d*d:
                continue
            r=Fraction(n*n,d*d)
            kind,nloops=decompose(r)
            table[(kind,nloops)]+=1
            if kind=='simple-cycle-rays' and nloops:
                countable.setdefault(nloops,[]).append(str(Fraction(n,d)))
    for key,count in sorted(table.items(),key=str):
        print(key,count)
    for nloops,v in sorted(countable.items()):
        print(f'maximum {nloops} variable cycles:',', '.join(v))
