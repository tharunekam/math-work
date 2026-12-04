"""Exact decimal transducer for 9m = 121D(m)+14."""
from collections import defaultdict, deque


def graph():
    initial=[(a,14) for a in range(10)]
    forward,reverse=defaultdict(list),defaultdict(list)
    queue=deque(initial);seen=set(initial)
    while queue:
        a,c=v=queue.popleft()
        for b in range(10):
            delta=c+121*abs(b-a)-9*a
            if delta%10:
                continue
            w=b,delta//10
            forward[v].append(w);reverse[w].append(v)
            if w not in seen:
                seen.add(w);queue.append(w)
    ends={v for v in seen if v[0]>0 and v[1]==9*v[0]}
    live=set(ends);queue=deque(ends)
    while queue:
        for v in reverse[queue.popleft()]:
            if v not in live:
                live.add(v);queue.append(v)
    return [v for v in initial if v in live],ends,{v:[w for w in forward[v] if w in live] for v in live}


def difference(n):
    s=str(n)
    return int(''.join(str(abs(int(a)-int(b))) for a,b in zip(s,s[1:])) or '0')


def candidates(max_digits):
    initial,ends,forward=graph()
    states=[(v,v[0]) for v in initial]
    scale=1
    for k in range(1,max_digits+1):
        for v,m in states:
            if v in ends:
                yield m
        if k<max_digits:
            scale*=10
            states=[(w,m+w[0]*scale) for v,m in states for w in forward[v]]
