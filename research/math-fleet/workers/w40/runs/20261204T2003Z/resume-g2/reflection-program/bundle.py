"""Cluster pair cores and encode shared clause sets with their unchanged branch trees."""
from pathlib import Path
from collections import Counter
from argparse import ArgumentParser
from hashlib import sha256
from time import monotonic
import json, struct,lzma,subprocess
HERE=Path(__file__).resolve().parent
def encode(seq,width):
    z=1
    for x in reversed(seq):z=z<<width|x
    return z
def delta_page(ids):
    w=1
    for i in range(len(ids)-1,0,-1):
        d=ids[i]-ids[i-1];k=d.bit_length()-1
        w=(w<<(2*k+1))|((d-(1<<k))<<(k+1))|(1<<k)
    return w<<16|ids[0]
def indices(bits):
    while bits:
        l=bits&-bits;yield l.bit_length()-1;bits-=l
def packtree(ts):
    z=1
    for x in reversed(ts):
        if not x:z<<=1
        else:z=(z<<12)|(abs(x)<<2)|((x<0)<<1)|1
    return z
def tree_decode(z):
    while z>1:
        if z&1:
            t=(z>>2)&1023;yield -t if (z>>1)&1 else t;z>>=12
        else:yield 0;z>>=1
    assert z==1
def groups(rows,k):
    by_cost=sorted(range(len(rows)),key=lambda i:-rows[i][2]*rows[i][1].bit_count())
    bases=[];groupids={}
    for i in by_cost:
        _,s,w,_=rows[i];size=s.bit_count()
        if len(bases)<k:
            best=len(bases);bases.append((0,0,0))
        else:
            def cost(j):
                b,v,n=bases[j];u=(b|s).bit_count()
                return (u-n)*v+(u-size)*w,j
            best=min(range(k),key=cost)
        b,v,n=bases[best];b|=s;bases[best]=b,v+w,b.bit_count();groupids[i]=best
    return bases,groupids
def main():
    p=ArgumentParser(description=__doc__);p.add_argument('cores',type=Path);p.add_argument('trees',type=Path)
    p.add_argument('work',type=Path);p.add_argument('--k',type=int,nargs='+',default=[8,16,32,64,128])
    a=p.parse_args();work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    rows=[]
    for l,t in zip(a.cores.read_text().splitlines(),a.trees.read_text().splitlines(),strict=True):
        u,v,n,_,*ids=l.split();x,y,_,_,*tree=t.split();assert (u,v)==(x,y)
        ts=list(map(int,tree)); bits=sum(1<<int(i) for i in ids)
        assert max(map(abs,ts))<1024
        packed=packtree(ts);assert ts==list(tree_decode(packed)) and len(ts)==2*int(n)-1
        rows.append(((int(u[1:]),int(v[1:])),bits,len(ts),packed))
    report=[]
    for k in a.k:
        begin=monotonic();bases,ids=groups(rows,k)
        codes=[];records=[]
        lines=['import Init',f'namespace W40Bundles{k}']
        for j,(s,_,_) in enumerate(bases):
            ordered=list(indices(s));pages=[delta_page(ordered[z:z+32]) for z in range(0,len(ordered),32)]
            text=','.join(map(hex,pages));codes.append(pages)
            lines+=[f'private def group{j} : List Nat := ['+text+']']
        lines+=['def bundles := #['+','.join('group'+str(j) for j in range(k))+']']
        (work/f'g{k}.txt').write_text('\n'.join(' '.join(map(str,indices(s))) for s,_,_ in bases)+'\n')
        (work/f'i{k}.txt').write_text(' '.join(str(ids[i]) for i in range(len(rows)))+'\n')
        w=(k-1).bit_length()
        for i,((u,v),s,_,tree) in enumerate(rows):
            assert not s&~bases[ids[i]][0]
            records.append((((tree<<w)|ids[i])<<18)|((v<<9)|u))
        for j in range(0,len(rows),24):
            lines+=[f'private def trees{j//24} : List Nat := ['+','.join(map(hex,records[j:j+24]))+']']
        lines+=['def trees := #['+','.join('trees'+str(j//24) for j in range(0,len(rows),24))+']',f'end W40Bundles{k}']
        src=('\n'.join(lines)+'\n').encode();(work/f'Bundle{k}.lean').write_bytes(src)
        rec=dict(groups=k,shared_clauses=sum(x[2] for x in bases),smallest=min(x[2] for x in bases),largest=max(x[2] for x in bases),
                 assignment_probe_upper_bound=sum(x[1]*x[2] for x in bases),lean_data_bytes=len(src),
                 lean_data_sha256=sha256(src).hexdigest(),seconds=round(monotonic()-begin,3))
        print(rec,flush=True);report.append(rec)
    (HERE/'bundle-size.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
