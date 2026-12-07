"""Compare every independent line-cover count and require a negative result."""
from pathlib import Path
def load(path):return [list(map(int,line.split()))for line in Path(path).read_text().splitlines()]
a=load('inside-ordinary-covers.log');b=load('independent-inside-lines.log');assert len(a)==len(b)==176
nodes=0;cases=0;sufficient=0
for i,(p,q) in enumerate(zip(a,b)):
 assert [p[0],p[1],p[2],p[5],p[6],p[8],p[9]]==[q[0],q[1],q[2],q[3],q[4],q[5],q[7]]
 assert p[0]==i and p[-1]==q[-1]==0;cases+=q[4];sufficient+=q[5];nodes+=q[6]
print('PASS 176/176 states,',cases,'ordinary-fibre partitions,',sufficient,'initially supported,',nodes,'C++ search nodes, zero line covers.')
