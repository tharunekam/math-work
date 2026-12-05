"""Generate the dense or elementary comparator CNFs for 204 cells using contiguous prefix variables."""
from pathlib import Path
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('variant',choices=['bare','seventeen','local','parity'])
parser.add_argument('output',type=Path)
options=parser.parse_args()
n=204
cells=list(range(1,n+1))
nv=n
clauses=[]
def add(*xs):
    row=[]
    for x in xs:
        if x is True:return
        if x is False:continue
        assert isinstance(x,int) and x
        if -x in row:return
        if x not in row:row.append(x)
    clauses.append(row)
def opposite(v):
    return not v if isinstance(v,bool) else -v
for d in range(1,(n-1)//2+1):
    for a in range(n-2*d):add(*[-cells[a+j*d] for j in range(3)])
for d in range(1,(n-1)//16+1):
    for a in range(n-16*d):add(*[cells[a+j*d] for j in range(17)])
def prefix(xs,cap):
    global nv
    rows=[[True]+[False]*(cap+1)]
    for i,x in enumerate(xs):
        before=rows[-1]
        after=[True]
        for k in range(1,cap+2):
            if k>i+1:
                after.append(False)
                continue
            a,b=before[k],before[k-1]
            nv+=1
            y=nv
            after.append(y)
            add(opposite(a),y)
            add(opposite(b),-x,y)
            add(-y,a,b)
            add(-y,a,x)
            if k>1:add(-y,after[k-1])
        rows.append(after)
    add(opposite(rows[-1][cap+1]))
    return rows
for d in ([1,2] if options.variant=='parity' else [1]):
    for a in range(d):
        xs=cells[a::d]
        cap=16 if d==1 else 8
        p=prefix(xs,cap)
        for w,b in [(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)]:
            if options.variant=='bare' or (options.variant=='seventeen' and w!=17):continue
            for s in range(len(xs)-w+1):
                for k in range(cap+1):
                    end=p[s+w][k+b] if k+b<=cap+1 else False
                    add(opposite(p[s][k]),end)
options.output.write_text(f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in clauses))
