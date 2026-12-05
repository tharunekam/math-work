"""Compare shared residue masks over adjacent learned clauses at equal storage per row."""
from pathlib import Path
from argparse import ArgumentParser
import random,sys,json
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(Path(__file__).resolve().parents[1]/'cert'),str(root)]
from emit_signotope import read_proof


def index_data(vs,rows):
    occ=[0]*(2*len(vs)+1)
    planes=[0]*max(map(len,rows)).bit_length()
    for i,ls in enumerate(rows):
        bit=1<<i
        for l in ls:occ[l]|=bit
        for j in range(len(planes)):
            if len(ls)&(1<<j):planes[j]|=bit
    return occ,planes


def groups(reasons,size,rate,total):
    width=size*rate
    repeat=((1<<(((total+width-1)//width)*width))-1)//((1<<width)-1)
    out=[]
    for a in range(0,len(reasons),size):
        res=0
        for hs in reasons[a:a+size]:
            for q in hs:res|=1<<(q%width)
        out.append((res,res*repeat))
    return out


def work(i,row,pool,initial,occ,rows):
    false=0;active=pool & ((1<<i)-1);planes=initial.copy()
    def mark(l):
        nonlocal false,active
        if false>>l&1:return
        false|=1<<l;active &= ~occ[l^1];b=occ[l]
        for k,c in enumerate(planes):planes[k]=c^b;b&=~c
    for l in row:mark(l)
    for count in range(1,len(occ)+1):
        cand=active
        for c in planes[1:]:cand&=~c
        cl=cand&~planes[0]
        if cl:
            j=cl.bit_length()-1;assert j<i and all(false>>l&1 for l in rows[j]);return count
        assert cand
        j=cand.bit_length()-1
        ls=[l for l in rows[j] if not (false>>l&1)];assert j<i and len(ls)==1
        mark(ls[0]^1)
    raise ValueError(i)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for name in ['cnf','lrat','out']:p.add_argument(name,type=Path)
    p.add_argument('--count',type=int,default=230);p.add_argument('--rate',type=int,default=48)
    p.add_argument('--sizes',type=int,nargs='+',default=[1,2,4,8,16,32,64])
    a=p.parse_args();vs,db,hs,bound=read_proof(a.cnf,a.lrat);occ,planes=index_data(vs,db)
    selected=sorted(random.Random(20261205).sample(range(len(hs)),min(len(hs),a.count)))
    result={}
    for g in a.sizes:
        ss=groups(hs,g,a.rate,len(db))
        per=[work(bound+j,db[bound+j],ss[j//g][1],planes,occ,db) for j in selected]
        stats={'sample_size':len(per),'total':sum(per),'mean':sum(per)/len(per),'max':max(per),'hash_buckets':a.rate*g,'groups':len(ss)}
        result[g]=stats;print(g,stats,flush=True)
        a.out.write_text(json.dumps(result,indent=2)+'\n')
