"""Check every local row lookup through the newest-first representation of the W140 kernel."""
import argparse
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import runpy
import sys

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('source',type=Path)
p.add_argument('decoder',type=Path)
p.add_argument('exact',type=Path)
p.add_argument('block_tools',type=Path)
a=p.parse_args()
s=a.source.read_text()
if (s.count('entry rows (pos-1-j)')!=1 or
    s.count('scan start expected parents k (pos+1) (c::rows)')!=2 or
    s.count('def checked (start n : Nat)')!=1):
    raise ValueError('Unrecognized streaming checker')
os.environ.update(W140_EXACT_TOOLS=str(a.exact.resolve()),
                  W140_REFERENCE_VALIDATOR=str(a.exact.resolve()/'validate.py'),
                  W140_BLOCK_TOOLS=str(a.block_tools.resolve()))
sys.path.insert(0, str(a.exact.resolve()))
base,parents=runpy.run_path(str(a.decoder))['decode'](a.source)
groups=[tuple(map(int,z)) for z in re.findall(r'theorem block\d+ : W140Blocks.checked (\d+) (\d+) expected parents = true',s)]
seen=local_reads=cross=forward_index=reverse_index=exported=0
for start,length in groups:
    if start!=base+seen:raise ValueError('Discontinuous block')
    rows=[]
    for pos in range(start,start+length):
        for j in parents[pos-base]:
            if j>=pos:raise ValueError('Non-prior reference')
            if j<start:
                cross+=1
                continue
            k=max(0,max(0,pos-1)-j)
            if rows[k]!=j:raise ValueError('Wrong newest-first lookup')
            reverse_index+=k+1;forward_index+=j-start+1;local_reads+=1
        rows.insert(0,pos)
        seen+=1
if len(parents)<seen or any(parents[seen:]):raise ValueError(f'Row count mismatch or nonempty padding: {seen} vs {len(parents)}')
print(json.dumps({'source_sha256':sha256(s.encode()).hexdigest(),'groups':len(groups),
    'all_rows_checked_during_construction':seen,'all_reads':local_reads+cross,'local_reads':local_reads,
    'prior_group_or_input_reads':cross,'old_logical_index_steps':forward_index,
    'newest_first_index_steps':reverse_index},indent=2))
