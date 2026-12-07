"""Exact regular cyclic blow-up optimum on every order 6N, with independent controls."""
from hashlib import sha256
import json
from pathlib import Path


def compute(limit):
    best = [0, 0]
    options = [[], [1]]
    checksum = sha256()
    control_steps = 0
    first_ties = []
    for n in range(2, limit + 1):
        lower = (n + 1) // 2
        lo, hi = lower - 1, n
        while hi - lo > 1:
            a = (lo + hi) // 2
            b = n - a
            if a * n <= 3 * a * b + best[b]:
                lo = a
            else:
                hi = a
        candidates = [a for a in (lo, hi) if a >= lower]
        values = [(min(a * n, 3 * a * (n - a) + best[n - a]), a)
                  for a in candidates]
        value = max(v for v, _ in values)
        winners = [a for v, a in values if v == value]
        if n <= 2048:
            full = [(min(a*n, 3*a*(n-a) + best[n-a]), a)
                    for a in range(lower, n+1)]
            vmax = max(v for v, _ in full)
            assert value == vmax and winners == [a for v,a in full if v==vmax]
            control_steps += len(full)
        assert best[-1] <= value
        if n >= 3:
            m = (n - 1) // 2
            assert 2 * value > n*n + m*m
        n2 = n*n
        # The two strict inequalities are equivalent to t*n^2 - n < value < t*n^2.
        above = 5*n2 - 2*value
        below = 5*n2 - 2*(value+n)
        assert above > 0 and above*above > 13*n2*n2
        assert below <= 0 or below*below < 13*n2*n2
        checksum.update((str(n)+' '+str(value)+' '+','.join(map(str,winners))+'\n').encode())
        if len(winners)==2 and len(first_ties)<12:
            first_ties.append([n,winners])
        best.append(value)
        options.append(winners)
    return best,options,checksum.hexdigest(),control_steps,first_ties


def main():
    limit=100000
    f,opt,digest,visits,ties=compute(limit)
    bases=[]
    for n in range(3,17):
        a=(n-1)//2
        bases.append(dict(N=n,largest_small_upper_doubled=n*n+a*a,
                          maximum=f[n],attaining_heavy=opt[n]))
    rows=[]
    for n in [1,2,3,4,5,6,7,8,9,10,16,21,32,60,100,256,1000,10000,100000]:
        tail=n
        columns=[]
        while tail:
            a=opt[tail][0]
            columns.append(a)
            tail-=a
        true_value=0
        tail=0
        for a in reversed(columns):
            assert tail<=a
            true_value=min(a*(a+tail),3*a*tail+true_value)
            tail+=a
        assert sum(columns)==n and true_value==f[n]
        rows.append(dict(N=n,vertices=6*n,maximum_edges=f[n],profile=columns))
    print(json.dumps(dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        verified_orders=limit,binary_vs_linear_through=2048,linear_control_candidates=visits,
        finite_induction_base=bases,first_double_maxima=ties,selected_actual_maximizers=rows,
        integer_sequence_sha256=digest,integer_sequence_format='N F(N) comma-joined-heavy-choices, LF; N=2..100000'),
        sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    main()
