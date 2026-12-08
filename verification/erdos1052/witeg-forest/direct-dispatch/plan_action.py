"""Validate workflow selection and bind the proposed GitHub Actions matrix."""
import json
import os
from pathlib import Path
import re
from run_rows import HERE, choose, reference_rows, split_shards

event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
inputs=(event.get('inputs') or {}) if os.environ['GITHUB_EVENT_NAME']=='workflow_dispatch' else json.loads((HERE/'request.json').read_text())
def number(key, fallback, low, high):
    val=int(inputs.get(key) or fallback)
    if not low <= val <= high:
        raise ValueError(key+' is out of bounds')
    return val
bases=str(inputs.get('bases') or '')
if bases and not re.fullmatch(r'[0-9]+(?:,[0-9]+)*',bases):
    raise ValueError('Use a comma-separated list of natural numbers')
start=number('start',0,0,921); count=number('count',0,0,922)
rows=choose(reference_rows(), start, count, bases)
shards=min(len(rows),number('shards',64,1,128))
groups=split_shards(rows,shards)
resume=number('resume_run',0,0,10**16)
parallel=number('parallel',4,1,8)
matrix=json.dumps({'include':[{'shard':i} for i in range(shards)]},separators=(',',':'))
with open(os.environ['GITHUB_OUTPUT'],'a') as out:
    for key,value in dict(matrix=matrix, start=start, count=count, bases=bases, shards=shards,
                          parallel=parallel,resume=resume).items():
        out.write(f'{key}={value}\n')
