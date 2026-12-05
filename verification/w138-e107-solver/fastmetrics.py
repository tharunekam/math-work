"""Measure exact row skipping and actual mask writes for the batched pure propagation checker."""
from pathlib import Path
import json,sys
from group_bench import solve,trim_lrat
import tempfile,gzip
def measure(cert,group):
    with tempfile.NamedTemporaryFile() as f:
        f.write(gzip.decompress(cert.read_bytes()));f.flush()
        vs,allrows,base,steps=trim_lrat(f.name)
    ids=base+[i for i,c,h in steps];off={j:i for i,j in enumerate(ids)}
    rows=[allrows[j-1][1] for j in base]+[c for i,c,h in steps]
    variables=sorted({abs(l) for c in rows for l in c});dv={v:i for i,v in enumerate(variables)}
    rows=[[2*dv[abs(l)]+int(l>0) for l in c] for c in rows]
    proofs=[[off[j] for j in hs] for i,c,hs in steps]
    checks=useful=writes=offers=passes=0;maxpass=0
    for t in range(0,len(proofs),group):
        a=len(base)+t;claims=rows[a:a+group];n=len(claims);full=(1<<n)-1;bad=0
        st=[0]*(2*len(variables))
        for k,c in enumerate(claims):
            for v in c:st[v]|=1<<k
        pool=sorted({j for h in proofs[t:t+n] for j in h});count=0
        while bad & full != full:
            count+=1;assert count<=32
            for j in pool:
                checks+=1
                active=(full-(full&bad)) & (full<<max(0,j+1-a))
                c=rows[j];all_bits=may=active
                for v in c:
                    old=st[v]
                    all_bits,may=all_bits & old,all_bits | (may & old)
                gate=active&may
                if not gate:continue
                useful+=1
                old=tuple(st[v] for v in c)
                add=gate
                for q in old:add&=q
                bad|=add
                for i,v in enumerate(c):
                    offered=gate
                    for k,q in enumerate(old):
                        if k!=i:offered&=q
                    offers+=1
                    if offered & ~st[v^1]:
                        writes+=1;st[v^1]|=offered
        passes+=count;maxpass=max(maxpass,count)
    print(json.dumps({'claims':len(proofs),'group':group,'passes':passes,'max_passes':maxpass,
         'row_checks':checks,'nonempty_gate':useful,'considered_array_writes':offers,
         'actual_array_writes':writes,'all_case_bits_closed':True},indent=2),flush=True)
if __name__=='__main__':measure(Path(sys.argv[1]),128)
