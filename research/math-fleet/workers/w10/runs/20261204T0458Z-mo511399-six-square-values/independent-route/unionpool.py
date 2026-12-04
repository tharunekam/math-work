import csv,gzip,json,sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from gcd_cliques import compute
pool=defaultdict(set)
with gzip.open(sys.argv[1],'rt') as f:
    for r in csv.DictReader(f,delimiter='\t'):
        pool[tuple(int(r[k]) for k in ['a','b','c'])].add(F(int(r['x_numerator']),int(r['x_denominator'])))
for r in Path(sys.argv[2]).read_text().splitlines():
    t,b,c,n,d,y=map(int,r.split());pool[1,b,c].add(F(n,d))
report=[compute(a,pts) for a,pts in pool.items()]
Path(sys.argv[3]).write_text(json.dumps(report,indent=2)+'\n')
print([(r['original'],sum(c['nodes'][-1] for c in r['charts']),sum(len(c['found']) for c in r['charts'])) for r in report])
