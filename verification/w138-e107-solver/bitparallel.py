"""Replay entire groups in parallel using bitwise masks of compatible problem cases."""
import argparse, json
from pathlib import Path
from pools import info
def project(path,group):
    ids,rows,proof=info(path);base=len(ids);width=1+max(v for c in rows for v in c)
    total_scans=0;max_scans=0;clause_visits=0;literal_visits=0
    for a in range(0,len(proof),group):
        claims=rows[base+a:base+a+group];n=len(claims)
        pool=sorted({v for h in proof[a:a+group] for v in h})
        live=(1<<n)-1;false=[0]*(width+1)
        for k,c in enumerate(claims):
            for l in c:false[l]|=1<<k
        bound=base+a;count=0
        while live:
            count+=1;changed=False
            for j in pool:
                # Only use the previously certified rows for each individual conclusion.
                hd=live & ~((1<<max(0,j-bound+1))-1)
                if not hd:continue
                clause_visits+=1;effective=hd;c=rows[j]
                pre=[]
                for l in c:pre.append(effective);effective &=false[l]
                if effective:live&=~effective;changed=True
                right=hd;literal_visits+=len(c)
                for l,left in zip(reversed(c),reversed(pre)):
                    proposed=left&right
                    add=proposed&~false[l^1]
                    if add:false[l^1]|=add;changed=True
                    right &= false[l]
            if not changed and live:raise ValueError(f"failing cases {a}:{hex(live)}")
        total_scans+=count;max_scans=max(max_scans,count)
    return {"group":group,"rows":len(proof),"sum_group_passes":total_scans,"max_group_passes":max_scans,
            "pool_row_visits":clause_visits,"literal_visits":literal_visits,"result":"ALL_CASE_BITS_CONTRADICTIONS"}
if __name__=='__main__':
    pa=argparse.ArgumentParser(description=__doc__);pa.add_argument("proof",type=Path);pa.add_argument("--group",type=int,default=128)
    x=pa.parse_args();print(json.dumps(project(x.proof,x.group),indent=2),flush=True)
