"""A direct five-phase schedule under explicit nonconstant-Y inequalities.

These are sufficient conditions, not a claimed complete height-three test.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'frontier'))
from height_schedule import verify


def maximum(values):
    return max(values, default=0)


def conditions(x, y, a, q, s, p, t):
    m = len(x)
    return (len(y) == m-1 and all(v >= 1 for v in tuple(x)+tuple(y))
            and 1 <= a < q < s < m and 0 <= p < t < m
            and maximum(x[:a]) == x[0]
            and maximum(x[1:q]) == x[a]
            and maximum(x[a+1:s]) == x[q]
            and maximum(x[q+1:]) == x[s]
            and maximum(y[:a]) <= x[p]
            and maximum(x[p+1:t]) <= y[a] == x[t]
            and maximum(y[a+1:s]) <= x[t]
            and (s == m-1 or maximum(x[t+1:]) <= y[s])
            and y[p] == y[q-1]
            and maximum(y[:q-1]) <= y[p]
            and maximum(y[p+1:t]) <= y[p]
            and (t == m-1 or maximum(y[q:]) <= y[t]))


def schedule(x, y, a, q, s, p, t):
    x, y = tuple(x), tuple(y)
    m = len(x)
    assert conditions(x, y, a, q, s, p, t)
    w = [(0, 3, 0)]
    for j in range(p + 1):
        w.append((1, 2, 0 if j == 0 else x[j-1]))
        w.append((2, 3 if j == p else 2, 0 if j == 0 else y[j-1]))
    w.append((1, 1, x[p]))
    for i in range(1, a + 1):
        w.append((0, 3 if i == a else 1, x[i-1]))
        w.append((1, 3 if i == a else 1, y[i-1]))
    for j in range(1, q):
        w.append((2, 1, y[j-1]))
        w.append((0, 3 if j == q-1 else 2, x[j]))
    for j in range(p + 1, t):
        w.append((2, 2, y[j-1]))
        w.append((1, 2, x[j]))
    w.append((2, 3, y[t-1]))
    w.append((1, 1, y[a]))
    for i in range(a + 1, s):
        w.append((0, 3 if i == s-1 else 1, x[i]))
        w.append((1, 3 if i == s-1 else 1, y[i]))
    for j in range(q + 1, m):
        w.append((2, 1, y[j-1]))
        w.append((0, 3 if j == m-1 else 2, x[j]))
    for j in range(t + 1, m):
        w.append((2, 2, y[j-1]))
        w.append((1, 2, x[j]))
    for j in range(s + 1, m):
        w.append((1, 1, y[j-1]))
        w.append((0, 1, x[j]))
    result = tuple(w)
    verify(x, y, max((1,)+x+y), result)
    return result


if __name__ == '__main__':
    import json
    cases = [
        ((1,2,3,2,1,1,1), (1,1,1,3,2,1), 1,2,3,5,6),
        ((1,2,3,2,1), (2,2,2,2), 1,2,3,2,3),
        ((1,2,3,1,3,2,1), (1,1,1,1,1,1), 1,2,4,5,6),
    ]
    result=[]
    for x,y,a,q,s,p,t in cases:
        w=schedule(x,y,a,q,s,p,t)
        result.append({'x':x,'y':y,'parameters':[a,q,s,p,t],'events':len(w)})
    print(json.dumps({'formula_examples':result,'target_search_used':False,
                     'scope':'stated sufficient inequalities only'}))
