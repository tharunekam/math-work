"""Cross-check the diameter search against direct subsets for small diameters."""
import itertools
import math
from pathlib import Path
import subprocess
import sys
from verify import audit

HERE = Path(__file__).resolve().parent
def q(x, y):
    return x*x+x*y+y*y

def expected(d, count):
    """Exact minimum for a cardinality in each of the specified small lenses."""
    b = math.isqrt(2*d)+1
    mins = set()
    for u in range(1, b+1):
        for v in range(u+1):
            if q(u,v) != d:
                continue
            points = [(x,y) for x in range(-b,b+1) for y in range(-b,b+1)
                      if max(q(x,y),q(x-u,y-v)) <= d and x*v != y*u]
            for subset in itertools.combinations(points,count-2):
                cfg=((0,0),(u,v),*subset)
                record=audit(cfg)
                if not record['collinear_triples'] and max(record['distinct_squared_lengths']) <= d:
                    mins.add(len(record['distinct_squared_lengths']))
    return min(mins,default=math.inf)

cases = 0
for diameter in (1,3,4,7,9):
    for n in (3,4,5,6,7):
        m = expected(diameter,n)
        for k in (1,2,3,4,10):
            output = subprocess.check_output([str(HERE/(sys.argv[1] if len(sys.argv)>1 else 'diameter_control')),str(diameter),
                                              str(diameter),str(k),str(n)],text=True)
            assert ('WITNESS' in output) == (m <= k), (diameter,n,k,m,output)
            cases += 1
print(f'PASS: {cases} existence checks against direct enumeration')
