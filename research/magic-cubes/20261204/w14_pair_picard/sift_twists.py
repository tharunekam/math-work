"""Apply ordinary Cartier bounds to all cube classes on the bad-prime support."""
from itertools import product
from pathlib import Path
from math import prod
import re

rows = Path(__file__).with_name("all_cubic_sieve.txt").read_text().splitlines()
support = (2, 3, 5, 7, 11, 17, 19, 37)
admissible = {e: {prod(p**a for p, a in zip(support, exponents))
                  for exponents in product(range(3), repeat=len(support))}
              for e in (1,2)}
for row in rows:
    match = re.fullmatch(r"e (\d+) p (\d+) generator (\d+) trace (-?\d+) total multiplicity \[(\d+), (\d+), (\d+)\]",row)
    if not match:
        continue
    e,p,zeta,trace,*multiplicity = map(int,match.groups())
    allowed = {pow(zeta,j,p) for j in range(3) if multiplicity[j]}
    previous = len(admissible[e])
    admissible[e] = {k for k in admissible[e] if pow(k,-e*((p-1)//3),p) in allowed}
    if len(admissible[e]) != previous:
        print("e",e,"p",p,"remaining",len(admissible[e]))
assert admissible == {1:{2},2:set()}
print("remaining cube classes",sorted(admissible[1]),sorted(admissible[2]))
