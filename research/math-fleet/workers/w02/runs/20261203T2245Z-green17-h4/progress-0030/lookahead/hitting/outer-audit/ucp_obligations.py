"""Derive the complement of each already-UCP-conflicting frontier region as original-H4 LRAT."""
import json,sys
from hashlib import sha256
from audit import HERE,HIT,mask

def main():
    cell=int(sys.argv[1]);dest=HERE/f'tail-{cell}'
    base=HIT.parent.parent/'certificate/h4.cnf'
    assert sha256(base.read_bytes()).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
    rows=[]
    for line in base.read_text().splitlines()[1:]:
        lits=list(map(int,line.split()[:-1]));rows.append((mask(lits),lits[0]>0))
    def prove(c):
        red=mask(v for v in c if v>0);blue=mask(v for v in c if v<0);h=[]
        assert not red&blue
        while True:
            count=len(h)
            for i,(bits,positive) in enumerate(rows,1):
                if bits&(red if positive else blue):continue
                unknown=bits&~(blue if positive else red)
                if unknown&(unknown-1):continue
                h.append(i)
                if not unknown:return h
                if positive:red|=unknown
                else:blue|=unknown
            if len(h)==count:return []
    def check(c,h):
        red=mask(v for v in c if v>0);blue=mask(v for v in c if v<0)
        for j,i in enumerate(h):
            bits,p=rows[i-1];assert not(bits&(red if p else blue))
            remaining=bits&~(blue if p else red)
            if j==len(h)-1:assert remaining==0
            else:
                assert remaining.bit_count()==1
                if p:red|=remaining
                else:blue|=remaining
    proofs=[];all_obs=json.loads((dest/'obligations.json').read_text());unproved=[]
    for i,entry in enumerate(all_obs):
        cube=entry['cube'];h=prove(cube)
        if h:check(cube,h);proofs.append((cube,h))
        else:unproved.append(i)
    with (dest/'original-unit-clauses.lrat').open('w') as out:
        for k,(cube,h) in enumerate(proofs,1):print(len(rows)+k,*(-v for v in cube),0,*h,0,file=out)
    summary={'external_obligations':len(all_obs),'original_RUP_discharged':len(proofs),'remaining_indices':unproved}
    (dest/'original-unit-report.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
    print({k:v for k,v in summary.items() if k!='remaining_indices'})
if __name__=='__main__':main()
