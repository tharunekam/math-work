"""Test coefficientwise inequalities between logarithms of normalized ghost functions."""
from fractions import Fraction as Q
import json
from pathlib import Path


def logs(k, m, n, trunc):
    arr = {(0, 0): [Q(1)] + [Q(0)] * trunc}
    lg = {(0, 0): [Q(0)] * (trunc + 1)}
    for i in range(1, k + 1):
        h = n - k + i
        for j in range(i + 1):
            curr = []
            for p in range(trunc + 1):
                v = Q(0)
                if j < i:
                    v += arr[i - 1, j][p] / (m-j)
                    if p:
                        v += Q(i-j, (m-j)*h) * curr[-1]
                if j:
                    v += arr[i-1,j-1][p]
                    if p:
                        v += Q(i-j+1,h) * arr[i,j-1][p-1]
                curr.append(v)
            arr[i,j] = curr
            a = [p / curr[0] for p in curr]
            b = [Q(0)]
            for t in range(1,trunc + 1):
                b.append(t*a[t] - sum(b[u]*a[t-u] for u in range(1,t)))
            lg[i,j] = b
    return arr, lg


def run():
    # Log coefficients times their degree, with positive constants discarded.
    negatives = {}
    counts = {}
    for k in range(1,8):
        for m in sorted({k,k+1,2*k+1}):
            for n in sorted({k,k+1,2*k+1}):
                arr, lg = logs(k,m,n,14)
                for (i,j),v in lg.items():
                    tests = {'log L ≥ 0': (0,0)}
                    if (i-1,j-1) in lg: tests['diagonal increment'] = (i-1,j-1)
                    if (i-1,j) in lg: tests['vertical increment'] = (i-1,j)
                    if (i,j-1) in lg: tests['horizontal increment'] = (i,j-1)
                    for name,other in tests.items():
                        a, b = arr[i,j], arr[other]
                        quotient = [b[0]/a[0]]
                        for t in range(1,len(v)):
                            quotient.append((b[t] - sum(quotient[h]*a[t-h] for h in range(t))) / a[0])
                            tag = 'positive coeff in reciprocal for '+name
                            if quotient[-1] > 0 and tag not in negatives and name != 'log L ≥ 0':
                                negatives[tag] = {'k':k,'m':m,'n':n,'i':i,'j':j,'degree':t,'coefficient':str(quotient[-1])}
                            counts[name] = counts.get(name,0)+1
                            val = v[t]-lg[other][t]
                            if val<0 and name not in negatives:
                                negatives[name] = {'k':k,'m':m,'n':n,'i':i,'j':j,'degree':t,'coefficient_times_degree':str(val)}
    result = {'compared':counts,'first_negative':negatives}
    print(json.dumps(result,indent=2))
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    run()
