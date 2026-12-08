"""Extend a five-block catalogue run using only previously unchecked four-cycle orders."""
from fractions import Fraction as F
from pathlib import Path
import argparse,hashlib,json
from cycle_ratios import orderings,plan,run

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('seeds','campaign','first','remaining','engine','out'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--level',type=int,choices=(6,7),required=True);p.add_argument('--max-additional-cost',type=int,required=True)
    a=p.parse_args();a.out.mkdir(exist_ok=True)
    raw=a.seeds.read_bytes();seeds=json.loads(raw);campaign=json.loads(a.campaign.read_bytes());sha=hashlib.sha256(raw).hexdigest()
    assert sha==campaign['seeds_sha256'];orders=list(orderings(6));tasks=[]
    bases=json.loads(a.first.read_bytes())['receipts']+[json.loads(f.read_bytes()) for f in a.remaining.glob('*.json')]
    assert len(bases)==len({v['table'] for v in bases})
    for base in bases:
        assert base['seeds_sha256']==sha
        i=base['table'];old={orders.index(tuple(q['order'])) for q in base['plans']}
        target=set(campaign['tables'][i-1]['plans'][str(a.level)]['indices']);new=target-old
        cost=sum(plan(seeds[i-1][1],orders[j])[-1] for j in new)
        if cost<=a.max_additional_cost:tasks.append((cost,i,base,new,target))
    for cost,i,base,new,target in sorted(tasks):
        fp=a.out/f'table-{i:02d}-k{a.level}.json'
        if fp.exists():
            old=json.loads(fp.read_bytes());assert old['table']==i and old['seeds_sha256']==sha and old['incremental_unsigned_ratios']==cost
            continue
        if new:
            d=run(a.seeds,i,a.engine,(),new);assert d['total_primitive_unsigned_ratios']==cost
        else:d={'plans':[],'additional_rows':[],'engine_output_sha256':None}
        hits={}
        for n,k,idx in base['additional_rows']+d['additional_rows']:
            t=F(n,k);assert t not in hits or hits[t]==idx
            hits[t]=idx
        plans=base['plans']+d['plans'];combined={orders.index(tuple(v['order'])) for v in plans}
        assert len(combined)==len(plans) and target.issubset(combined)
        result=dict(table=i,seeds_sha256=sha,coverage_level=a.level,base_campaign_sha256=base['campaign_sha256'],
                    base_output_sha256=base['engine_output_sha256'],target_campaign_sha256=hashlib.sha256(a.campaign.read_bytes()).hexdigest(),
                    incremental_unsigned_ratios=cost,incremental_engine_output_sha256=d['engine_output_sha256'],
                    extra_orders=sorted(new),plans=sorted(plans,key=lambda v:tuple(v['order'])),known_rows=base['known_rows'],
                    total_primitive_unsigned_ratios=sum(v['primitive_unsigned_ratios'] for v in plans),
                    total_signed_square_survivors=sum(v['signed_square_survivors'] for v in plans),
                    additional_rows=[[t.numerator,t.denominator,hits[t]] for t in sorted(hits)])
        tmp=fp.with_suffix('.tmp');tmp.write_text(json.dumps(result,separators=(',',':'))+'\n');tmp.replace(fp)
        five=[v for v in result['additional_rows'] if len(v[-1])>=5]
        print(i,cost,len(hits),five,flush=True)
        if five:return
if __name__=='__main__':main()
