"""Filter primitive Pluecker coordinates by parity of the saturated row lattice."""
import itertools
from pathlib import Path

def odd_possible(w):
    q=[[0]*5 for _ in range(5)]
    for z,(i,j) in zip(w,itertools.combinations(range(5),2)):
        q[i][j]=z
        q[j][i]=-z
    a,b=next((i,j)for i,j in itertools.combinations(range(5),2) if q[i][j]%2)
    free=[i for i in range(5) if i not in (a,b)]
    return (sum(q[i][b] for i in free)%2==1 and sum(q[a][i] for i in free)%2==1)

if __name__=='__main__':
    base=Path(__file__).resolve().parent
    for stage in [2,3,4,5]:
        source=base/f'rowhigher{stage}.log'
        if not source.exists():continue
        checked=0
        good=[]
        for line in source.read_text().splitlines():
            if line.startswith('orbit '):
                checked+=1
                size,*w=map(int,line.split()[1:])
                if odd_possible(w):good.append((size,w))
        print(f'stage={stage} checked={checked} odd_possible={len(good)}')
        for g in good:print(*g)
