"""Reduce the initial search to clauses whose every variable passes a support filter."""
from experiment import *
def var_tables(db,occ,buckets,span):
    out=[0]*buckets
    for l,bits in enumerate(occ):out[(l//2)//span%buckets]|=bits
    masks=[sum(1<<x for x in {(l//2)//span%buckets for l in row}) for row in db]
    return out,masks

def varflags(reasons,masks):
    z=0
    for j in reasons:z|=masks[j]
    return z

def permitted(mask,prior,out):
    bits=(1<<len(out))-1-mask
    while bits:
        l=bits&-bits
        prior &= ~out[l.bit_length()-1]
        bits-=l
    return prior

def screen(db,why,bound,occ,cnt,idx,buckets,span):
    col,masks=var_tables(db,occ,buckets,span)
    tot=0;mx=0;fr=0
    for t in idx:
        i=t+bound
        flag=varflags(why[t],masks)
        cand=permitted(flag,(1<<i)-1,col)
        assert all(cand>>j&1 for j in why[t])
        n=recover(i,db,occ,cnt,cand); assert n is not None,(i,flag)
        tot+=n;mx=max(mx,n);fr+=cand.bit_count()/i
    return dict(kind='variables',buckets=buckets,span=span,n=len(idx),hints=tot,max=mx,allowed_fraction=round(fr/len(idx),4))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--every',type=int,default=79)
    a.add_argument('--only',nargs=2,type=int)
    args=a.parse_args()
    vs,db,why,bd=read_proof(CNF,PROOF);occ,cnt=matrix(vs,db)
    idx=list(range(0,len(why),args.every))
    configs=[args.only] if args.only else [(k,s) for k in (16,24,32,40,48,64,96) for s in (1,4,(len(vs)+k-1)//k)]
    for k,s in configs:print(json.dumps(screen(db,why,bd,occ,cnt,idx,k,s)),flush=True)
