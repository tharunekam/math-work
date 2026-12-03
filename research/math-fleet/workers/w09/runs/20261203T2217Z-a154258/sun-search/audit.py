"""Independent scalar verifier for exact C++ witness output on selected intervals."""
from math import isqrt
from subprocess import check_output


def prime(n):
    return n >= 3 and n % 2 == 1 and all(n % d for d in range(3,isqrt(n)+1,2))


def fib(k):
    a,b=0,1
    for _ in range(k):
        a,b=b,a+b
    return a


for lo,hi in [(5,1014),(99001,100003),(30000000,30000851)]:
    # Independent index enumeration, full integer sums, and trial division per n.
    fibs=[fib(i) for i in range(2,60) if fib(i)<=hi]
    expected={}
    for n in range(lo|1,hi+1,2):
        options=sorted({a+b*b for a in fibs for b in fibs if a+b*b<=n-3 and (a%2 or b%2)})
        expected[n]=next(((w,n-w) for w in options if prime(n-w)),None)
    actual={}
    for line in check_output(['./search',str(lo),str(hi),'--detail'],text=True).splitlines():
        if line.startswith('witness '):
            _,n,w,p=line.split()
            assert int(n) not in actual
            actual[int(n)]=(int(w),int(p))
        elif line.startswith('UNCOVERED '):
            n=int(line.split()[1]); assert n not in actual; actual[n]=None
    assert actual==expected
    print(f'PASS {lo}..{hi} odd targets={len(actual)} exact first offset and prime agree via trial division')
