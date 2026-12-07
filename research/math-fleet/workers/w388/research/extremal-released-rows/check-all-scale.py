"""Check every two-cutoff incidence again by CRT on the phase vectors alone."""
from pathlib import Path
from math import prod
import json,sys
from ancestry import read_table
def crt(vector, ps):
    x,m=0,1
    for a,p in zip(vector,ps):
        x += m*((a-x)*pow(m,-1,p)%p)
        m *= p
    return x
def check(path,ref):
    bs=list(read_table(path));models=[];radii=[];checks=0
    for n,(ps,H,vs)in enumerate(bs):
        P=prod(ps);res=[crt(v,ps)for v in vs];starts=sorted({(-u)%P for u in res})
        assert len(starts)==len(vs)
        gaps=[b-a for a,b in zip(starts,starts[1:])]+[P+starts[0]-starts[-1]]
        radii.append(dict(prime=ps[-1],period=str(P),maximum_gap=H+1,starts=len(starts),
            largest_distance_between_starts=str(max(gaps)),min_width_for_every_placement=str(H+max(gaps))))
        for j,(Pj,hj,rs,g)in enumerate(models):
            count=children=0;gaps_profile=[]
            for b in res:
                number=0
                for a in rs:
                    z=(b-a)%Pj
                    if z<=H-hj:number += 1+(H-hj-z)//Pj
                count+=number;children+=number>0
            assert count==ref[n]['edge_counts_by_cutoff'][j]
            assert children==ref[n]['child_counts_by_cutoff'][j]
            correct=sum(min(dist,H-hj+1)for dist in g)
            assert correct<=Pj
            checks+=1
        models.append((P,H,res,gaps))
    return dict(checks=checks,normalized_phase_congruence='offset = CRT(new residues) - CRT(old residues) mod old primorial',thresholds=radii)
if __name__=='__main__':print(json.dumps(check(Path(sys.argv[1]),json.loads(Path(sys.argv[2]).read_bytes())['per_cutoff']),indent=2))
