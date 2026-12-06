"""Classify the complete and one-anomaly three-block supports of all sharp fifteen-colour rows."""
from collections import Counter
from itertools import combinations
from pathlib import Path

def sinks(mask,rows):
    r=[]
    while mask:
        i=next((i for i in range(15) if mask>>i&1 and not rows[i]&mask),None)
        if i is None:return None
        r.append(i);mask^=1<<i
    return r

def classify(word,rows):
    n=len(rows)
    blank=[sum(1<<j for j in range(n) if i==j or not ((rows[i]>>j | rows[j]>>i)&1)) for i in range(n)]
    components=[];left=(1<<n)-1
    while left:
        todo=left&-left;seen=0
        while todo:
            bit=todo&-todo;i=bit.bit_length()-1
            seen|=bit;todo=(todo|blank[i])&~seen
        left^=seen;components.append(seen)
    if len(components)!=3:return 'other'
    sizes=sorted(map(int.bit_count,components))
    if sizes not in [[5,5,5],[4,5,6]]:return 'other'
    count_missing=[sum((q&~blank[i]).bit_count() for i in range(n) if q>>i&1)//2 for q in components]
    if sum(count_missing)>1:return 'other'
    full=[q for q,removed in zip(components,count_missing) if not removed]
    assert all(len({blank[i] for i in range(n) if q>>i&1})==1 for q in full)
    if any(b=='1' and all(blank[i]>>j&1 for i,j in combinations(t,2))
           for t,b in zip(combinations(range(n),3),word)):return 'ordinary_blank_triangle'
    if len(full)==3:
        assert all(sinks(x|y,rows) for x,y in combinations(full,2))
        return 'complete'
    A,B=sorted(full,key=int.bit_count);C=next(q for q in components if q not in full)
    assert sinks(A|B,rows)
    ac,bc=bool(sinks(A|C,rows)),bool(sinks(B|C,rows))
    return 'one_anomaly_'+''.join(map(str,sorted(map(int.bit_count,components))))+'_'+str(int(ac))+str(int(bc))

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    for e,h in [(273,27),(274,30),(275,30)]:
        words=(root/f'{e}-h{h}.parents').read_text().splitlines();counts=Counter()
        for line in (root/f'e{e}-h{h}.rows.tsv').read_text().splitlines():
            ix,*rows=map(int,line.split());counts[classify(words[ix],rows)]+=1
        print(e,dict(sorted(counts.items())))
