"""Choose variable buckets minimizing support-set pollution in actual trimmed RUP hints."""
import heapq
from variable import *
def cluster(vs,db,why,nb,mode):
    variables=[{l//2 for l in row} for row in db]
    sig=[0]*len(vs)
    for i,h in enumerate(why):
        union=set().union(*(variables[j] for j in h));bit=1<<i
        for v in union:sig[v]|=bit
    weights = [1]*len(vs)
    if mode!='uniform':
        count=[0]*len(vs)
        for row in variables:
            for v in row:count[v]+=1
        weights = count if mode=='occurrence' else [(x+1)**0.5 for x in count]
    n=len(vs); clusters={i:([i],sig[i],sig[i].bit_count(),weights[i]) for i in range(n)}
    def dis(a,b):
        _,u,nu,wa=clusters[a];_,v,nv,wb=clusters[b]
        both=(u&v).bit_count()
        return wa*(nv-both)+wb*(nu-both)
    heap=[(dis(i,j),i,j) for j in range(n) for i in range(j)];heapq.heapify(heap)
    while len(clusters)>nb:
        while True:
            _,x,y=heapq.heappop(heap)
            if x in clusters and y in clusters:break
        a,u,_,wa=clusters.pop(x);b,v,_,wb=clusters.pop(y)
        others=list(clusters)
        clusters[n]=(a+b,u|v,(u|v).bit_count(),wa+wb)
        for x in others:heapq.heappush(heap,(dis(x,n),x,n))
        n+=1
    out=[0]*len(vs)
    for c,(_,items) in enumerate(sorted(clusters.items())):
        for v in items[0]:out[v]=c
    return out
def tables(db,occ,nb,part):
    col=[0]*nb
    for l,bits in enumerate(occ):col[part[l//2]]|=bits
    masks=[sum(1<<b for b in {part[l//2] for l in row}) for row in db]
    return col,masks
def report(vs,db,why,bd,occ,cnt,idx,k,mode,part):
    col,masks=tables(db,occ,k,part);hh=0;mx=0;fr=0;mask_sum=0
    for t in idx:
        i=t+bd;z=varflags(why[t],masks);allowed=permitted(z,(1<<i)-1,col)
        assert all(allowed>>j&1 for j in why[t])
        n=recover(i,db,occ,cnt,allowed);assert n is not None
        hh+=n;mx=max(mx,n);fr+=allowed.bit_count()/i;mask_sum+=z.bit_count()
    return dict(kind='variable_cluster',k=k,mode=mode,n=len(idx),hints=hh,max=mx,
                allowed_fraction=round(fr/len(idx),4),set_buckets=round(mask_sum/len(idx),2))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--every',type=int,default=79)
    a.add_argument('--modes',nargs='+',default=['uniform','sqrt','occurrence'])
    a.add_argument('--k',nargs='+',type=int,default=[40,48,56])
    args=a.parse_args();v,db,h,b=read_proof(CNF,PROOF);o,c=matrix(v,db);idx=list(range(0,len(h),args.every))
    work=Path(__file__).resolve().parent
    for k in args.k:
        for m in args.modes:
            fn=work/f'partition-{m}-{k}.json'
            if fn.is_file():p=json.loads(fn.read_text())
            else:
                p=cluster(v,db,h,k,m);fn.write_text(json.dumps(p)+'\n')
            print(json.dumps(report(v,db,h,b,o,c,idx,k,m,p)),flush=True)
