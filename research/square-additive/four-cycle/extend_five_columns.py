"""Extend verified four-cycle schedules, reusing every completed split."""
import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from cycle_ratios import orderings, plan, run
from five_column_campaign import schedules

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('seeds', 'base', 'out', 'engine'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--level',type=int,choices=range(4,9),required=True)
    args=parser.parse_args()
    raw=args.seeds.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    seeds=json.loads(raw)
    orders=list(orderings(5))
    covers,_,_=schedules(args.level)
    args.out.mkdir(parents=True,exist_ok=True)
    queue=[]
    for base_path in args.base.glob('*.json'):
        old=json.loads(base_path.read_bytes())
        i=old['table']
        assert old['seeds_sha256']==digest
        if (args.out/f'table-{i:03d}.json').exists():continue
        roots=seeds[i-1][1]
        costs=[plan(roots,o)[-1] for o in orders]
        mask=old['schedule_mask']
        assert [k for k in range(15) if mask>>k&1]==[orders.index(tuple(p['order'])) for p in old['plans']]
        assert sum(p['primitive_unsigned_ratios'] for p in old['plans'])==old['total_primitive_unsigned_ratios']
        cost,added=min((sum(c for k,c in enumerate(costs) if m>>k&1 and not mask>>k&1),m&~mask) for m in covers)
        queue.append((cost,i,mask,added,base_path))
    for cost,i,mask,added,base_path in sorted(queue):
        old_raw=base_path.read_bytes()
        old=json.loads(old_raw)
        assert old['schedule_mask']==mask
        if added:
            new=run(args.seeds,i,args.engine,(),{k for k in range(15) if added>>k&1})
            assert new['total_primitive_unsigned_ratios']==cost
        else:
            new={'plans':[],'additional_rows':[],'total_signed_square_survivors':0,'engine_output_sha256':None}
        hits={}
        for a,b,s in old['additional_rows']+new['additional_rows']:
            t=Fraction(a,b)
            if t in hits:assert hits[t]==s
            hits[t]=s
        result=dict(table=i,seeds_sha256=digest,support_limit=args.level,schedule_mask=mask|added,
                    previous_receipt_sha256=hashlib.sha256(old_raw).hexdigest(),previous_mask=mask,
                    incremental_mask=added,incremental_unsigned_ratios=cost,
                    incremental_output_sha256=new['engine_output_sha256'],known_rows=old['known_rows'],
                    total_primitive_unsigned_ratios=old['total_primitive_unsigned_ratios']+cost,
                    total_signed_square_survivors=old['total_signed_square_survivors']+new['total_signed_square_survivors'],
                    plans=sorted(old['plans']+new['plans'],key=lambda p:orders.index(tuple(p['order']))),
                    additional_rows=[[t.numerator,t.denominator,hits[t]] for t in sorted(hits)])
        assert any((result['schedule_mask']&c)==c for c in covers)
        dst=args.out/f'table-{i:03d}.json'
        tmp=dst.with_suffix('.tmp')
        tmp.write_text(json.dumps(result,separators=(',',':'))+'\n')
        tmp.replace(dst)
        if any(len(v)==5 for v in hits.values()):
            print('FIVE',result,flush=True)
            return
        print(i,cost,len(hits),flush=True)

if __name__=='__main__':main()
