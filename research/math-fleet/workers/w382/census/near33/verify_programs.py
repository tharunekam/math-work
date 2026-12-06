"""Independently attach the exact small-block partitions to every right-hand proof."""
from pathlib import Path
import hashlib,json,collections,sys
here=Path(__file__).resolve().parent
if len(sys.argv)!=2:raise SystemExit('usage: python verify_programs.py RANK_TABLE')
table=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(table).hexdigest()=='e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5'
assert len(table)==1<<20
full=(1<<45)-1
rows=[]
for d in range(1,30):
    for a in range(90-3*d):
        rows.append(sum(1<<(a+j*d) for j in range(4)))
def partition(av):
    best=[0]+[46]*45;cut=[0]*46
    for j in range(1,46):
        for k in range(max(0,j-20),j):
            rank=table[(av>>k)&((1<<(j-k))-1)]
            if best[k]+rank<best[j]:
                best[j]=best[k]+rank;cut[j]=j-k
    seq=[];j=45
    while j:n=cut[j];seq.append(n);j-=n
    return best[-1],list(reversed(seq))
def restore(w,prog):
    i=0;leaves=0;hist=collections.Counter()
    def rec(known,off):
        nonlocal i,leaves
        v=ord(prog[i])-ord('0');i+=1
        if v==0:
            leaves+=1
            forbidden=0
            for row in rows:
                missing=row&~known
                if missing and missing&(missing-1)==0:forbidden|=missing
            av=full&~((off|forbidden)>>45)
            b,parts=partition(av);assert b<=19,(w,prog,i)
            hist[b]+=1
            return parts
        assert 1<=v<=45
        p=v+44;n=1<<p
        return {'site':p,'no':rec(known,off|n),'yes':rec(known|n,off)}
    t=rec(w,0);assert i==len(prog)
    return t,leaves,hist
if __name__=='__main__':
    for name in ('windows19','windows18'):
        source=(here/(name+'.tsv')).read_bytes()
        records=[(int(w),int(b),prog) for w,b,prog in (l.split('\t') for l in source.decode().splitlines())]
        assert len(records)==len({w for w,b,p in records})
        trees={};leaves=0;hist=collections.Counter()
        for w,b,prog in records:
            assert b==19
            tree,n,h=restore(w,prog);trees[w]=tree;leaves+=n;hist.update(h)
        result={'words':len(records),'nodes':sum(len(p) for w,b,p in records),'leaves':leaves,'sum_bound_histogram':dict(sorted(hist.items())),'max_nodes':max(len(p) for w,b,p in records),'programme_sha256':hashlib.sha256(source).hexdigest(),'rank_table_sha256':hashlib.sha256(table).hexdigest(),'independent_rule':'Find all four-term progressions with exactly one unselected site, then minimize the sum of exact 20-site ranks over all contiguous partitions of the available right sites.'}
        (here/(name+'-trees.json')).write_text(json.dumps(trees,separators=(',',':'))+'\n')
        (here/(name+'-verified.json')).write_text(json.dumps(result,indent=2)+'\n');print(name,result,flush=True)
