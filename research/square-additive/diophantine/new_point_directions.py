"""Distinguish new independent auxiliary classes from the published marked-point subgroup."""
import argparse,json
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ['base','old','extra','out']:cli.add_argument('--'+k,type=Path,required=True)
    o=cli.parse_args();base=json.loads(o.base.read_bytes());en=json.loads(o.extra.read_bytes());old=json.loads(o.old.read_bytes());prior={i:set(map(F,xs)) for i,xs,v in old['cases']};out=[];ranks={}
    for i,xs,ker in en['cases']:
        Q=list(map(F,xs));known=prior.get(i,set());dependencies={b for a,b,t in ker};vectors={0};picks=[]
        # Keep old directions first. Within each band prefer the smallest rational height.
        order=sorted(range(len(Q)),key=lambda j:(Q[j] not in known,Q[j].numerator.bit_length()+Q[j].denominator.bit_length(),Q[j]))
        for j in order:
            mask=1<<j
            if any((z^mask) in dependencies for z in vectors):continue
            picks.append([j,str(Q[j]),Q[j] in known]);vectors|={v^mask for v in vectors}
        if picks:out.append([i,picks])
        rank=4-int(i in dict(base['live']))+len(picks);ranks[rank]=ranks.get(rank,0)+1
    res=dict(source_sha256=sha256(o.extra.read_bytes()).hexdigest(),prior_sha256=sha256(o.old.read_bytes()).hexdigest(),branch_catalog_sha256=sha256(o.base.read_bytes()).hexdigest(),ranks_on_enriched_charts=ranks,charts_with_new_direction=sum(any(not prev for j,s,prev in v) for i,v in out),additional_directions=sum(not prev for i,v in out for j,s,prev in v),direction_records=out);o.out.write_text(json.dumps(res,separators=(',',':'))+'\n');print({k:v for k,v in res.items() if k!='direction_records'})
if __name__=='__main__':main()
