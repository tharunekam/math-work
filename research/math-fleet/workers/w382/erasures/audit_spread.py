"""Benchmark the integer tree on a reproducible sample spanning the complete 45-site census."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from verify import all_rows,verify_tree

def run(pop,words,exe,out):
    source=out/f'spread-{pop}.jsonl'
    stats=out/f'spread-{pop}-stats.json'
    command=[str(exe),str(pop),str(words),str(source),str(stats)]
    start=time.monotonic()
    subprocess.run(command,check=True)
    elapsed=time.monotonic()-start
    expected=list(map(int,words.read_text().splitlines()))
    assert len(set(expected))==len(expected) and expected
    rows=all_rows();counts=Counter()
    seen=[]
    start=time.monotonic()
    with source.open() as f:
        for line in f:
            m,t=json.loads(line)
            n,l=verify_tree(t,m,40-pop,rows)
            seen.append(m);counts['nodes']+=n;counts['leaves']+=l
    assert seen==expected
    reference=json.loads(stats.read_bytes())
    assert len(seen)==reference['profiles'] and all(reference[k]==v for k,v in counts.items())
    record=dict(population=pop,command=command,profiles=len(seen),nodes=counts['nodes'],leaves=counts['leaves'],
                largest_tree=reference['largest'],generator_seconds=elapsed,verify_seconds=time.monotonic()-start,
                words_sha256=hashlib.sha256(words.read_bytes()).hexdigest(),
                trace_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),formal_replay='pending')
    (out/f'spread-{pop}-audit.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),Path(sys.argv[4]))
