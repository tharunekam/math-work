"""Exhaust the integer long-to-short criterion on two complete primorial periods."""
from math import factorial, gcd, prod


def check(primes, largest):
    Q, x = prod(primes), primes[-1]
    empty = {h: [all(gcd(b+i, Q) > 1 for i in range(1, h+1)) for b in range(Q)]
             for h in range(1, largest+1)}
    tested = structural = 0
    for split in range(1, len(primes)):
        F = primes[split:]
        early = prod(primes[:split])
        tail = prod(F)
        starts = {
            h: [sum(empty[h][b] for b in range(a, Q, early)) for a in range(early)]
            for h in empty
        }
        for H in empty:
            for a in range(early):
                if not starts[H][a]:
                    continue
                S = [i for i in range(H) if gcd(a+i+1, early) == 1]
                B = sum(max(sum(i % p == r for i in S) for r in range(p)) for p in F)
                assert len(S) <= B
                for h in range(1, H+1):
                    n, xh = H // h, h+x
                    u = B // n
                    true_counts = [sum(j*h <= i < (j+1)*h for i in S) for j in range(n)]
                    m = min(true_counts)
                    assert m <= u
                    structural += 1
                    if u > len(F):
                        continue
                    j = true_counts.index(m)
                    count = starts[h][(a+j*h) % early]
                    assert count*xh**m >= factorial(m)*tail
                    assert count*xh**u >= factorial(u)*tail
                    assert sum(empty[h])*xh**u >= factorial(u)*tail
                    tested += 1
    print(f'Q={Q}: {structural} disjoint-block inequalities, {tested} complete '
          'conditional and global factorial inequalities.')


if __name__ == '__main__':
    check((2, 3, 5, 7), 17)
    check((2, 3, 5, 7, 11), 23)
