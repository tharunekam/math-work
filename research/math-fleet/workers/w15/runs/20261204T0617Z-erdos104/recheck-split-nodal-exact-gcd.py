"""Independent characteristic-zero gcd replay using primitive integer pseudo-remainders."""
from functools import reduce
from importlib.util import spec_from_file_location, module_from_spec
from itertools import product
from math import gcd
from pathlib import Path

path = Path(__file__).with_name('check-split-nodal-all-parameters.py')
spec = spec_from_file_location('split_nodal', path)
base = module_from_spec(spec)
spec.loader.exec_module(base)


def primitive(a):
    while a and not a[-1]:
        a.pop()
    g = gcd(*a)
    if not g:
        return []
    return [n//(g if a[-1]>0 else -g) for n in a]


def rational_gcd(a, b):
    a, b = primitive(a), primitive(b)
    while b:
        if len(b) == 1:
            return [1]
        while len(a) >= len(b):
            k = len(a)-len(b)
            g = gcd(a[-1], b[-1])
            x, y = b[-1]//g, a[-1]//g
            a = [x*c-(y*b[j-k] if j>=k else 0) for j,c in enumerate(a)]
            a = primitive(a)
        a,b = b,a
    return a


if __name__ == '__main__':
    samples = [base.primitive_sample(2, 3, 2), base.primitive_sample(5, 7, 3)]
    histogram = {}
    for signs in product((1, -1),repeat=14):
        word = (1,)+signs
        exprs = [[sum(k*f[j] for k,f in zip(word,sample)) for j in range(13)] for sample in samples]
        h = tuple(rational_gcd(*exprs))
        assert h == ((0,0,0,1) if all(k==1 for k in word) else (1,))
        histogram[h] = histogram.get(h,0)+1
    print('Exact characteristic-zero gcd histogram:',histogram)
