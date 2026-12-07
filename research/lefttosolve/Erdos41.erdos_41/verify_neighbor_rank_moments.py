from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
rows = [[0,4,7,27,32,93,137,212,355,500,667,864],
        [4160,188800,16577,213441,21058,221826,37187,209411,12548,204932],
        [0,3,8,26,43,107,161,267,568]]
def differences(row):
    return Counter(a-b for a,b in product(row, repeat=2))
def dot(x,y):
    return sum(v*y[k] for k,v in x.items())
checks=0
for row in rows:
    for n in range(2,len(row)+1):
        full=differences(row[:n])
        triples=Counter(a+b+c for a,b,c in product(row[:n],repeat=3))
        assert dot(triples,triples)==6*n**3-9*n**2+4*n
        for m in range(1,n):
            old=differences(row[:m])
            tail=differences(row[m:n])
            assert dot(old,full)==m*n+m*m-m
            assert dot(tail,tail)==2*(n-m)**2-(n-m)
            exact=Q(dot(old,old),m*m)+Q(dot(full,full),n*n)-2*Q(dot(old,full),m*n)
            assert exact==(1-Q(m,n))*(2-Q(1,m))
            checks+=1
assert Q(1,2**17)+Q(4,2**21)+Q(30,2**24)<Q(1,2**16)
assert Q(1,128)+Q(2,225)<Q(1,49)
assert Q(2,7)+Q(1,128)<Q(1,3)
assert (Q(9,10)*Q(31,16))>Q(5,4)**2
assert Q(1,8)-Q(1,2**21)>Q(1,9)
assert 46**2>=4*512 and 3**2>=4*2
print(json.dumps({'rows':[len(x) for x in rows], 'exact_nested_checks':checks,
      'truncation_amplitude':4096,'onset':2**22,'sixth_gap_denominator':2**17,
      'clustering_coefficient':9216},indent=2))

