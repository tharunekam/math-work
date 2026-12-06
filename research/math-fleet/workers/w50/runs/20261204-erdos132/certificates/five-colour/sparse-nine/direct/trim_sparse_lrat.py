"""Read a CaDiCaL LRAT refutation and trim its RUP dependency graph."""
from pathlib import Path
from collections import Counter
import sys
def main(source,dest,clauses):
    rows={};stats=Counter();negHints=0;lastEmpty=None
    for ln in source.open():
        t=ln.split()
        if len(t)>1 and t[1]=='d':stats['del']+=1;continue
        j=int(t[0]);x=[int(n) for n in t[1:]]
        mid=x.index(0);c=x[:mid];h=x[mid+1:-1]
        assert x[-1]==0
        if not c:lastEmpty=j
        rows[j]=(c,h)
        if any(z<0 for z in h):stats['rat']+=1
        else:stats['rup']+=1
    assert lastEmpty is not None
    print('raw',dict(stats),'end',lastEmpty)
    live=set();todo=[lastEmpty]
    while todo:
        j=todo.pop()
        if j<=clauses or j in live:continue
        live.add(j)
        c,h=rows[j]
        if any(z<0 for z in h):negHints+=1
        todo.extend(abs(z) for z in h)
    if negHints:
        print('RAT dependencies',negHints,'kept',len(live),'need standard trimmed clauses, skipping RUP-only output')
        return
    ids={old:clauses+i+1 for i,old in enumerate(sorted(live))}
    with dest.open('w') as f:
        for j in sorted(live):
            c,h=rows[j]
            print(ids[j],*c,0,*[ids.get(z,z) for z in h],0,file=f)
    print('RUP-only trimmed',len(live),'rows',dest.stat().st_size,'bytes')
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
