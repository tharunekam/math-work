"""Generate kernel-checked exact per-tag floors from six certified donor-slab lists."""
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import json, sys, subprocess, time
from math import gcd, isqrt

ROOT=Path(__file__).resolve().parent
def early(p):
    return p>=2100 and p!=5849 and all((p+1)%q for q in [3,5,7,19])

@lru_cache(None)
def witness(p):
    if all(pow(a,p-1,p)==1 for a in [2,3,5,7,11]):
        return 0
    if p%2==0:return 2
    limit=isqrt(p)
    for f in range(3,min(limit,1000000)+1,2):
        if p%f==0:return f
    if limit*limit==p:return limit
    if limit<=1000000:raise ValueError(f'No nontrivial divisor found for {p}')
    # A failed Fermat congruence establishes compositeness externally. The
    # certificate accepts only the exhibited, kernel-checked proper divisor.
    c=1
    while True:
        x=y=2
        common=1
        while common==1:
            x=(x*x+c)%p
            y=(y*y+c)%p
            y=(y*y+c)%p
            common=gcd(abs(x-y),p)
        if common<p:return common
        c+=1

@lru_cache(None)
def slab(L,tags):
    ds=[1]
    for q in reversed(tags):
        ds += [d*q for d in ds if d*q<L]
    candidates=[]
    for d in ds:
        v=d
        while v<L:
            p=(1<<((L//v).bit_length()))*v-1
            if L<=p<2*L and early(p):candidates.append((p,d,witness(p)))
            v*=5849
    return candidates

def generate(row):
    data=[]
    for exp,price,blocks in row['levels']:
        for floors,obs in blocks:
            L=2**exp;tags=tuple(q for q,f in floors);slabs=[slab(L*2**k,tags) for k in range(6)]
            live=[(p,d) for es in slabs for p,d,v in es if v==0]
            verified=[]
            for q in tags:
                prices=[p for p,d in live if d>1 and min(t for t in tags if d%t==0)==q]
                raw=min(64*L,2*q*min(L,2**53)-1,*prices)
                verified.append([q,max(L,2*q-1,raw)])
            assert verified==floors,(exp,tags,verified,floors)
            data.append((L,list(tags),slabs,floors,[o[0] for o in obs]))
    return data

def entries(es):
    return '['+', '.join(f'⟨{p},{d},{c}⟩' for p,d,c in es)+']'
def pairs(xs):
    return '['+', '.join(f'({q},{f})' for q,f in xs)+']'
def main():
    row=json.loads((ROOT/'arithmetic-5849.json').read_text())
    ds=generate(row)
    recfile=ROOT/'prime-floor-verified.json'
    done=json.loads(recfile.read_text()) if recfile.exists() else []
    known={c['block'] for c in done if c['exit_code']==0}
    for j,(L,tags,slabs,floors,ords) in enumerate(ds):
        if j in known:continue
        name=f'Floor{j:03d}'; value='[\n  '+',\n  '.join(entries(es) for es in slabs)+'\n]'
        s=f'''module
prelude
public import PrimePoolCover
@[expose] public section
namespace WitegRow5849
open WitegPrimePoolCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def es{j:03d} : List (List Entry) := {value}
theorem floors_{j:03d} : checkedFloors 5849 {L} (2^53) {tags} es{j:03d} {pairs(floors)} = true := by decide +kernel
#print axioms floors_{j:03d}
end WitegRow5849
'''
        path=ROOT/(name+'.lean');path.write_text(s)
        t=time.monotonic();proc=subprocess.run(['flock','/tmp/oma-b0c4-lean.lock','./run','-o',name+'.olean',path.name],cwd=ROOT,capture_output=True,text=True)
        result={'block':j,'L':L,'tags':tags,'ordinals':ords,'slab_entries':sum(map(len,slabs)),'source_sha256':sha256(path.read_bytes()).hexdigest(),'seconds':round(time.monotonic()-t,3),'exit_code':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr}
        done.append(result);recfile.write_text(json.dumps(done,indent=2)+'\n')
        print(j,len(ds),result['slab_entries'],result['seconds'],proc.returncode,proc.stdout[:220],flush=True)
        if proc.returncode:sys.exit(1)

if __name__=='__main__':main()
