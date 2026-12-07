"""Form physical-search input from canonical no-transversal C11 occupancy matrices."""
from pathlib import Path
import json,sys
from itertools import combinations
source = json.loads(Path(sys.argv[1]).read_text())
tasks = []
for index,code in enumerate(source):
    matrix = [list(map(int,r)) for r in code.split('/')]
    assert len(matrix)==6 and all(len(r)==13 and sum(r)==13 for r in matrix)
    assert all(sum(r[j] for r in matrix)==6 and any(r[j]!=1 for r in matrix) for j in range(13))
    assert all(sum(u*v for u,v in zip(matrix[a],matrix[b]))==11 for a,b in combinations(range(6),2))
    def score(pair):
        a,b=pair
        z=[x*y for x,y in zip(matrix[a],matrix[b])]
        return (sum(t*t for t in z),sum(t>1 for t in z),-(a+b),-b)
    a,b=max(combinations(range(6),2),key=score)
    tasks.append((score((a,b)),index,a,b,matrix))
for _,index,a,b,matrix in sorted(tasks,reverse=True):
    print(index,6,13,a,b,*sum(matrix,[]))
