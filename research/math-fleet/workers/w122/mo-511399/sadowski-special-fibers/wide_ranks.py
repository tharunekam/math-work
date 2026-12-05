"""Handle the 16,032 complementary normalized triples, with rank evidence recorded per curve."""
from pathlib import Path
import gzip,json,sys
from prescribed_rank import compute,root

def main(part,parts):
    data=[json.loads(s) for s in gzip.open(root.parent/'prescribed'/'wide-complete.jsonl.gz','rt')]
    assert len(data)==len({tuple(v['abc']) for v in data})==16032
    data.sort(key=lambda v:(-len(v['marks']),v['abc']))
    dst=root/f'wide-ranks-{part}-of-{parts}.jsonl';done={tuple(json.loads(s)['abc']) for s in dst.read_text().splitlines()} if dst.exists() else set()
    with dst.open('a',buffering=1) as out:
        for row in data[part::parts]:
            abc=row['abc'];known=[x for x,y in row['marks']]
            if tuple(abc) in done:continue
            best=None;attempts=[]
            for effort in [0,2]:
                try:
                    rec=compute(abc,known,effort);attempts.append([effort,rec['lower'],rec['upper'],len(rec['reduced'])]);best=rec
                except Exception as exc:attempts.append([effort,str(exc)[:180]])
                if best and best.get('height'):break
            if best is None:best={'abc':abc}
            # height metadata is deterministic from the rational curve, subgroup and rank.
            best['uniform_bounds_passed']=bool(best.pop('height',None));best['attempts']=attempts
            print(json.dumps(best,default=int,separators=(',',':')),file=out,flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
