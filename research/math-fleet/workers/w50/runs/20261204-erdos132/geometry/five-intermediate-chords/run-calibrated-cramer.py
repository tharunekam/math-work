"""Project one calibrated chart at a time, then verify every real field left."""
from hashlib import sha256
from pathlib import Path
import argparse,fcntl,json,runpy
where=Path(__file__).resolve().parent
projection=runpy.run_path(str(where/'calibrated-cramer-support.py'))
fixed=runpy.run_path(str(where/'calibrated-fixed-angles.py'))
series=runpy.run_path(str(where/'grade-calibrated-series.py'))
save=series['save']

def run(root,model,ids):
    root.mkdir(parents=True,exist_ok=True)
    seeds=fixed['pair']['templates'](model)
    for s in ids:
        name=f'{model}-{s}'
        with (root/(name+'-grade.lock')).open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            src=root/(name+'-support.json');out=root/(name+'-grades.json')
            if not src.exists():
                support=projection['project'](model,s)
                save(src,support)
            support=json.loads(src.read_bytes())
            digest=sha256(src.read_bytes()).hexdigest()
            phases=[a['phase'] for a in support['phases']]
            if out.exists():
                completed=json.loads(out.read_bytes())
                if completed['support_sha256']==digest and [a['phase'] for a in completed['results']]==phases:
                    continue
            parts=root/(name+'-parts');parts.mkdir(exist_ok=True)
            result=[]
            for start in range(0,len(support['phases']),8):
                file=parts/f'{start}.json'
                packet=json.loads(file.read_bytes()) if file.exists() else None
                if packet is None or packet['source']!=digest or packet['first']!=start:
                    batch=[]
                    for row in support['phases'][start:start+8]:
                        words=set(support['generic_words'])|set(row['words'])
                        t=fixed['grade_phase'](model,seeds[s],tuple(row['phase']),words=words)
                        batch.append(dict(candidate_words=len(words),**t))
                    save(file,dict(first=start,source=digest,results=batch))
                packet=json.loads(file.read_bytes())
                assert packet['source']==digest and packet['first']==start
                result.extend(packet['results'])
            assert [t['phase'] for t in result]==[t['phase'] for t in support['phases']]
            save(out,dict(model=model,seed=s,support_sha256=digest,results=result))
            print(name,'fields',len(result),'pending',sum(t.get('pending',False) for t in result),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('model',choices=['triangle','ap'])
    p.add_argument('seeds',type=int,nargs='+')
    args=p.parse_args();run(args.root,args.model,args.seeds)
