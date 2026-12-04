"""Persist every first-released-edge shard before aggregating the exact three-release search."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from collections import Counter
import json, subprocess

root=Path(__file__).resolve().parent
shards=root/'three-release-shards'
shards.mkdir(exist_ok=True)
rows=(root/'seed-input.txt').read_bytes()

def run(index):
    out=shards/f'shard-{index:02d}.jsonl'
    proc=subprocess.run([str(root/'multi_moments'),'3',str(index)],input=rows,capture_output=True,check=True)
    data=proc.stdout
    summary=json.loads(data.splitlines()[-1]);assert summary['kind']=='summary'
    out.write_bytes(data)
    return index,summary

counts=Counter()
with ThreadPoolExecutor(max_workers=4) as pool:
    pending=[pool.submit(run,i) for i in range(66)]
    for future in as_completed(pending):
        index,row=future.result()
        counts.update({k:v for k,v in row.items() if k not in ['kind','release_count']})
        print(index, row['scopes'], row['moments_0_1'], row['moments_0_1_2_by_endpoints'], row['three_bridge_survivors'], flush=True)
assert counts['scopes']==50116
(root/'three-release-summary.json').write_text(json.dumps(counts,indent=2)+'\n')
print(dict(counts))
