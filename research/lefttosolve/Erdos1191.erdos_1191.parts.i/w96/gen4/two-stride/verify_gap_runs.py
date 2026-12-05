"""Check the tagged endpoint construction and the exact finite fixed-ratio inequality."""
from itertools import combinations


def sidon(marks):
    return len({b-a for a, b in combinations(marks, 2)}) == len(marks)*(len(marks)-1)//2


def check_runs():
    configs = 0
    for bits in range(1 << 8):
        F = [i for i in range(8) if bits >> i & 1]
        if not sidon(F):
            continue
        for r in range(1, 9):
            scale = 2 * max(7,r) + 1
            lo = [scale * (4**i) for i in range(r)]
            start = 3*(lo[-1]+r+7)
            high = [start + x + i for i,x in enumerate(lo)]
            union = sorted(F + lo + high)
            assert sidon(union)
            assert all(high[i] - lo[i] == start+i for i in range(r))
            configs += 1
    return configs


def check_shift_bound():
    instances = 0
    for bits in range(1<<12):
        A = [i for i in range(12) if bits>>i & 1]
        if not sidon(A):
            continue
        for N in range(1,13):
            for C in (1,2,3,5):
                M = sum(a<=C*N for a in A)
                fast = sum(b-a<=N and b<=C*(b-a) for a,b in combinations(A,2))
                for h in range(1,7):
                    T,U = C*N+h-1,N+h-1
                    den = 6*(T+U)**2
                    num = U*den - U*(U+1)*(2*U+1)
                    assert (fast-h+1)*h*den <= (h+M-1)*num
                    instances+=1
    return instances


if __name__ == '__main__':
    print(check_runs(),'prefix/run cases;',check_shift_bound(),'exact finite shift inequalities')
