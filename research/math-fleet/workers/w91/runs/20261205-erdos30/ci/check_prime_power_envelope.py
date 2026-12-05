"""Check the exact small Sidon capacities and inclusive multiplicative prime-power bounds."""
import json
from math import isqrt


def capacities(last):
    best = [0] * (last+1)
    visited = 0
    def extend(marks, occupied):
        nonlocal visited
        visited += 1
        best[marks[-1]] = max(best[marks[-1]], len(marks))
        for right in range(marks[-1]+1,last+1):
            newbits = sum(1 << (right-left) for left in marks)
            if occupied & newbits == 0:
                extend(marks+[right], occupied | newbits)
    extend([1], 0)
    for n in range(1,last+1):
        best[n] = max(best[n], best[n-1])
    return best,visited


def prime_powers(limit):
    orders = set()
    for p in range(2,limit+1):
        if any(p % k == 0 for k in range(2,isqrt(p)+1)):
            continue
        q = p
        while q <= limit:
            orders.add(q)
            q *= p
    return sorted(orders)


def main():
    best,visited = capacities(40)
    orders = prime_powers(512)
    tests = 0
    for N in range(1,len(best)):
        for q in orders:
            assert min(q,N//q)+1 <= best[N]
            assert not (best[N] <= q and q*best[N] <= N)
            tests += 1
    rational = 0
    for n in range(1,257):
        for d in range(n):
            left = n-d
            exact = (n*n)//left
            assert exact == n+d+(d*d)//left
            assert exact*left <= n*n < (exact+1)*left
            rational += 1
    window = 0
    for q in range(2,513):
        for N in sorted({1, q-1,q,q+1,q*(q//2),q*q-2,q*q-1}):
            smallest = (q*N+q*q-2)//(q*q-1)
            assert N>0 and q*N <= (q*q-1)*smallest and N < q*smallest
            assert N//q+1 <= smallest
            window += 1
    print(json.dumps({"inclusive_lengths_exhausted":40,"normalized_rulers_enumerated":visited,
                      "tested_prime_powers":len(orders),"exact_capacity_pairs":tests,
                      "integer_exclusion_endpoints":rational,"strict_averaging_endpoints":window,
                      "exact_capacities_1_through_40":best[1:],
                      "formal_status":"finite independent validation; pinned Lean run separate"},indent=2))

if __name__ == "__main__":
    main()
