"""Run the frozen centered-hexagon input in independent, resumable shards."""
import argparse
from concurrent.futures import ThreadPoolExecutor,as_completed
import gzip
import hashlib
import json
from pathlib import Path
import subprocess


def digest(s):return hashlib.sha256(s).hexdigest()


def main():
    opts=argparse.ArgumentParser();opts.add_argument('binary',type=Path)
    opts.add_argument('--workers',type=int,default=4);opts.add_argument('--shard-size',type=int,default=2048)
    args=opts.parse_args();binary=args.binary.resolve();binary_hash=digest(binary.read_bytes())
    b=Path(__file__).resolve().parent
    whole=gzip.decompress((b/'centered_grid_input.txt.gz').read_bytes())
    inp=whole.splitlines(keepends=True); n,m=map(int,inp[0].split());start=3+n+m
    header=b''.join(inp[:start]);rows=inp[start:]
    dest=b/'centered_grid_shards';dest.mkdir(exist_ok=True)
    def solve(k):
        block=rows[k:k+args.shard_size];content=header+b''.join(block)
        out=dest/f'{k:07d}.json';h=digest(content)
        if out.exists():
            old=json.loads(out.read_text())
            if old['input_sha256']==h and old['binary_sha256']==binary_hash and old['exit']==0:return old
        proc=subprocess.run([binary],input=content,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
        lines=proc.stdout.decode().splitlines(); final=lines[-1].split();counts=dict(zip(final[::2],map(int,final[1::2])))
        assert counts['strata']==len(block) and counts['candidates']==len(lines)-1
        assert counts['strata']==sum(counts[x] for x in ['rational','irrational_lines','planes','rank_zero'])
        report={'first_row':k,'rows':len(block),'input_sha256':h,'binary_sha256':binary_hash,'exit':proc.returncode,
            'counts':counts,'candidate_rows':lines[:-1],'stdout_sha256':digest(proc.stdout)}
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(report,sort_keys=True)+'\n');tmp.replace(out)
        return report
    records=[]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        jobs=[pool.submit(solve,i) for i in range(0,len(rows),args.shard_size)]
        for job in as_completed(jobs):
            records.append(job.result())
            if len(records)%10==0:print(f'{len(records)} / {len(jobs)} shards',flush=True)
    records.sort(key=lambda r:r['first_row']);assert [r['first_row'] for r in records]==list(range(0,len(rows),args.shard_size))
    counts={k:sum(r['counts'][k] for r in records) for k in records[0]['counts']};assert counts['strata']==len(rows)
    summary={'shards':len(records),'shard_size':args.shard_size,'entire_input_sha256':digest(whole),'binary_sha256':binary_hash,'counts':counts,
        'candidates':[v for r in records for v in r['candidate_rows']]}
    (b/'centered_grid_summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print(json.dumps(summary),flush=True)

if __name__=='__main__':main()
