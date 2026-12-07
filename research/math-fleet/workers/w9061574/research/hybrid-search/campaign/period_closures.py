"""Decide the previously scheduled small-period searches by the exact density obstruction."""
from pathlib import Path
import hashlib, importlib.util, json, math

here = Path(__file__).resolve().parent
source = here / '../../hybrid-fibers/two-dimensional/hybrid_pool_obstruction.py'
spec = importlib.util.spec_from_file_location('obstruction', source.resolve())
obstruction = importlib.util.module_from_spec(spec)
spec.loader.exec_module(obstruction)
cases = [(5040,7),(5040,3),(5040,12),(75600,35),(98280,7),(65520,12),(15120,7),(15120,12),
         (75600,3),(98280,21),(46200,35),(27720,5),(34320,3),(65520,7),(110880,7),
         (166320,7),(221760,35),(720720,35)]

def exact_period(t):
    g = math.gcd((1 << t)-1, 3**t-1)
    n = g
    primes=[]
    for p in range(2, 2000001):
        if p*p > n:
            break
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
    if n != 1:
        assert n < 2000001**2
        assert all(n % d for d in range(2,math.isqrt(n)+1))
        primes.append(n)
    assert 5 in primes and 7 in primes
    result = obstruction.test_pool(t,primes)
    assert result['prime_count'] == len(primes)
    result['gcd_decimal_sha256']=hashlib.sha256(str(g).encode('ascii')).hexdigest()
    result['primes']=primes
    result['scheduled_degrees']=[d for T,d in cases if T==t]
    return result

if __name__ == '__main__':
    print(json.dumps({'obstruction_source':'bc362b78a60273c1668c2318261402a7168ca533',
                      'number_of_scheduled_cases':len(cases),
                      'periods':[exact_period(t) for t in sorted({t for t,d in cases})]},indent=2))
