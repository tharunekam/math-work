"""Compare exact reusable suffix certificates across the entire prefix catalogue or a sample."""
from collections import Counter
from pathlib import Path
import gzip,json
import numpy as np
from half_search import setup_rows
HERE=Path(__file__).resolve().parent
ROWS=setup_rows()
def coeffs(entries,den,target,yes=0,no=0):
    co=[0]*90;cost=0
    for a,d,w,b,p in entries:
        cost+=p*b
        for i in range(a,a+w*d,d):co[i]+=p
    cost+=sum(max(0,den-v) for i,v in enumerate(co[45:]) if not no>>i&1)
    cost-=sum(max(0,v-den) for i,v in enumerate(co[45:]) if yes>>i&1)
    return co[:45],cost-(target+1)*den

def leaves(tree,target,yes=0,no=0):
    if tree[0]=='s':
        i=tree[1];yield from leaves(tree[2],target,yes|1<<i,no);yield from leaves(tree[3],target,yes,no|1<<i)
        return
    d,ww=(0,[(tree[1],1)]) if tree[0]=='c' else (tree[1],tree[2])
    rr=[]
    for ix,p in ww:
        m,w,q,a,step=ROWS[ix];rr.append([a,step,w,w-q,p])
    yield coeffs(rr,d,target,yes,no)

def pick(candidates,universe):
    available=list(range(len(candidates)));uncovered=universe;chosen=[]
    while uncovered:
        best=max(available,key=lambda i:(uncovered&candidates[i]).bit_count())
        gain=uncovered&candidates[best]
        if not gain:break
        chosen.append(best);uncovered^=gain;available.remove(best)
    return chosen,uncovered

def analyse(P,k):
    target=40-k
    X=np.array([[int(m>>i&1) for i in range(45)] for m in P],dtype=np.int64)
    costs=[];groups=[];names=[]
    def add_rows(name,row):
        j=len(costs);costs.extend(row);groups.append((j,len(costs)));names.append(name)
    for ln in gzip.open(HERE/'size23-costs.jsonl.gz','rt'):
        w=json.loads(ln);add_rows(['global',w['mask']],[coeffs(w['rows'],w['denominator'],target)])
    for ln in gzip.open(HERE/'size23-refined.jsonl.gz','rt'):
        m,t=json.loads(ln);add_rows(['split',m],list(leaves(t,target)))
    coverage=[];full=(1<<len(P))-1
    for start in range(0,len(costs),128):
        batch=costs[start:start+128]
        A=np.array([a for a,b in batch],dtype=np.int64);b=np.array([b for a,b in batch],dtype=np.int64)
        dots=X@A.T
        comparison=(dots>b).T
        coverage.extend(int.from_bytes(v.tobytes(),'little') for v in np.packbits(comparison,axis=1,bitorder='little'))
    covers=[]
    for begin,end in groups:
        common=full
        for v in coverage[begin:end]:common&=v
        covers.append(common)
    chosen,remaining=pick(covers,full)
    return {'prefix_size':k,'suffix_target':target,'sample_or_population':len(P),'uncovered':remaining.bit_count(),'greedy_certificates':len(chosen),
        'largest_single_certificate_coverage':max(x.bit_count() for x in covers),'selected': [names[i] for i in chosen]}
if __name__=='__main__':
    for k in [23,22,21]:
        f=HERE/'size23-masks.txt' if k==23 else HERE/'survey'/f'sample{k}.txt'
        P=list(map(int,f.read_text().split()));z=analyse(P,k)
        (HERE/'survey'/f'cross-price-{k}.json').write_text(json.dumps(z,indent=2)+'\n')
        print({a:b for a,b in z.items() if a!='selected'},flush=True)
