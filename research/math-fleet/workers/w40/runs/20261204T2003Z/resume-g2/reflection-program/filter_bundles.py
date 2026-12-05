"""Select bounded-size membership filters preserving each exact required clause core."""
from pathlib import Path
from argparse import ArgumentParser
from bisect import bisect_right
from hashlib import sha256
import heapq,json,re,subprocess,time
import numpy as np
HERE=Path(__file__).resolve().parent

def options(ids,active,weight):
    n=len(ids);t=len(active);pos=np.arange(n); ix=np.searchsorted(ids,active)
    assert (ids[ix]==active).all()
    opts=[(0,n*weight,0,n)]
    # Cover local positions by broad bins, alternate residues, or a lightly mixed ordinal.
    for b in sorted({max(8,round(t*f/8)*8) for f in (.25,.4,.6,.8,1,1.3,1.6,2,2.5,3.2,4,5,6,8)} | {n}):
        if b>n:continue
        keys=[pos*b//n, pos%b, ids%b, ((ids*40503+16911)&65535)%b,((ids*32483)^((ids*32483)>>13))%b]
        best=(n+1,0,None)
        for tag,key in enumerate(keys):
            bitmap=np.zeros(b,dtype=bool);bitmap[key[ix]]=True
            count=int(bitmap[key].sum())
            if count<best[0]:best=(count,tag,bitmap)
        count,tag,bm=best
        mask=int.from_bytes(np.packbits(bm,bitorder='little').tobytes(),'little')
        code=(((1<<b)|mask)<<3)|tag
        # The extra leading "0x" and comma are already reserved for all entries.
        cost=(code.bit_length()+3)//4-1
        if count==n:continue
        opts.append((cost,count*weight,code,count))
    bycost={}
    for o in opts:
        if o[0] not in bycost or o[1]<bycost[o[0]][1]:bycost[o[0]]=o
    hull=[]
    for o in sorted(bycost.values()):
        if hull and o[1]>=hull[-1][1]:continue
        while len(hull)>1:
            a,b=hull[-2:]
            if (a[1]-b[1])*(o[0]-b[0])>(b[1]-o[1])*(b[0]-a[0]):break
            hull.pop()
        hull.append(o)
    return hull

def tag_keys(tag,b,n,ids):
    rank=np.arange(n)
    return [lambda:rank*b//n,lambda:rank%b,lambda:ids%b,lambda:((ids*40503+16911)&65535)%b,
            lambda:((ids*32483)^((ids*32483)>>13))%b][tag]()

def main():
    p=ArgumentParser(description=__doc__);p.add_argument('cores',type=Path);p.add_argument('work',type=Path)
    p.add_argument('--k',type=int,default=64);p.add_argument('--budgets',type=int,nargs='+',default=(350000,400000,440000))
    p.add_argument('--trees',type=Path,required=True);p.add_argument('--cnf',type=Path,required=True);p.add_argument('--assumptions',type=Path,required=True)
    a=p.parse_args();w=a.work.resolve();k=a.k
    groups=[np.array(list(map(int,s.split())),dtype=np.int64) for s in (w/f'g{k}.txt').read_text().splitlines()]
    ix=list(map(int,(w/f'i{k}.txt').read_text().split()));core=[]
    for s in a.cores.read_text().splitlines():
        x,y,l,_,*c=s.split();core.append((int(l)*2-1,np.array(list(map(int,c)),dtype=np.int64)))
    opts=[options(groups[j],c,n) for j,(n,c) in zip(ix,core,strict=True)]
    src=(w/f'Bundle{k}.lean').read_text(); results=[] 
    def filt(codes):
        lines=['namespace W40Filter']
        for j in range(0,len(ix),32):lines+=['private def s'+str(j//32)+' : List Nat := ['+','.join(map(hex,codes[j:j+32]))+']']
        lines+=['def filters := #['+','.join('s'+str(i) for i in range((len(ix)+31)//32))+']','end W40Filter']
        return '\n'.join(lines)+'\n'
    fixed=len((src+filt([0]*len(ix))).encode())
    def event(i,j):
        x,y=opts[i][j:j+2]
        return (-(x[1]-y[1])/(y[0]-x[0]),i,j)
    for budget in a.budgets:
        if budget<fixed:continue
        picks=[0]*len(ix);cost=fixed
        q=[event(i,0) for i,o in enumerate(opts) if len(o)>1];heapq.heapify(q)
        while q:
            _,i,j=heapq.heappop(q);new=opts[i][j+1][0]-opts[i][j][0]
            if cost+new>budget:continue
            picks[i]=j+1;cost+=new
            if j+2<len(opts[i]):heapq.heappush(q,event(i,j+1))
        codes=[opts[i][j][2] for i,j in enumerate(picks)];data=(src+filt(codes)).encode(); assert len(data)==cost
        path=w/f'Filter{k}_{budget}.lean';path.write_bytes(data)
        output=[];weighted=0
        for i,(g,z,(weight,c)) in enumerate(zip(ix,codes,core,strict=True)):
            ids=groups[g]
            if z:
                mask=z>>3;b=mask.bit_length()-1
                bits=np.unpackbits(np.frombuffer(mask.to_bytes((b+8)//8,'little'),dtype=np.uint8),bitorder='little')
                keys=tag_keys(z%8,b,len(ids),ids)
                ids=ids[bits[keys].astype(bool)]
            assert set(c)<=set(ids) and len(ids)==opts[i][picks[i]][3]
            output.append(' '.join(map(str,ids)));weighted+=weight*len(ids)
        gs=w/f'fg{k}_{budget}.txt';gs.write_text('\n'.join(output)+'\n'); ii=w/f'fi{k}.txt';ii.write_text(' '.join(map(str,range(len(ix))))+'\n')
        cmd=[w/'replay_bundles',a.cnf,a.assumptions,a.trees,gs,ii];proc=subprocess.run(cmd,text=True,capture_output=True,check=True)
        trial=json.loads(proc.stdout);trial.update(k=k,budget=budget,source_bytes=len(data),source_sha256=sha256(data).hexdigest(),
                       filtered_memberships=sum(opts[i][j][3] for i,j in enumerate(picks)),one_sweep_clause_visits=weighted,
                       matrix_path=gs.name,source_file=path.name)
        results.append(trial);print(trial,flush=True)
    (HERE/f'filter{k}-replay.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main()
