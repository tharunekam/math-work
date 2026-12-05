"""Collect missing rank rows into one compressed supplement per shard."""
import base64,gzip,json,sys
from stream_wide import data_index
from segments import rows
from prescribed_rank import compute,root

def missing(shard):
    seen={tuple(r['abc']) for r in rows(root/f'wide-ranks-{shard}-of-8.jsonl')};results=[]
    for row in data_index()[shard::8]:
        abc=row['abc']
        if tuple(abc) in seen:continue
        hits=[x for x,y in row['marks']];r=None;attempts=[]
        for e in [0,2]:
            try:r=compute(abc,hits,e);attempts.append([e,r['lower'],r['upper'],len(r['reduced'])])
            except Exception as exc:attempts.append([e,str(exc)[:150]])
            if r and r.get('height'):break
        if r is None:r={'abc':abc}
        r['uniform_bounds_passed']=bool(r.pop('height',None));r['attempts']=attempts;results.append(r)
    data=gzip.compress(json.dumps(results,default=int,separators=(',',':')).encode(),mtime=0)
    print(base64.b64encode(data).decode(),flush=True)

if __name__=='__main__':missing(int(sys.argv[1]))
