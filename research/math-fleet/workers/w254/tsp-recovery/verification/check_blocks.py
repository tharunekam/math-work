"""Audit the exact finite control graph of both endpoint-recovery programs."""
from pathlib import Path
from functools import cache
from hashlib import sha256
import argparse, json, re

def graph(program):
    ops=[]
    for line in program.splitlines():
        match=re.match(r'^  \.(\w+) (.*?)(?:,|\])$',line)
        if match:
            tag,args=match.groups()
            if tag in ('branchN','branchR'):
                yes,no=map(int,args.split()[-2:])
                ops.append(tuple(dict.fromkeys((yes,no))))
            else:
                ops.append((len(ops)+1,))
    return ops

def intervals(lean):
    literal=lean.split('def programIntervals : List Interval :=',1)[1].split('def intervalValid',1)[0]
    return [(int(lo),int(hi),tuple(map(int,ex.split(',')))) for lo,hi,ex in
            re.findall(r'\((\d+),(\d+),\[([\d,]+)\]\)',literal)]

def costs(ops,blocks):
    assert [pc for lo,hi,_ in blocks for pc in range(lo,hi+1)]==list(range(len(ops)))
    result=[]
    for lo,hi,exits in blocks:
        @cache
        def traverse(p):
            edges=ops[p]
            assert edges
            assert all(q in exits or p<q<=hi for q in edges)
            return (max(1 if q in exits else 1+traverse(q)[0] for q in edges),
                    frozenset(v for q in edges for v in ((q,) if q in exits else traverse(q)[1])))
        for p in range(lo,hi+1):
            assert traverse(p)[0]<=hi+1-p
        length,ends=traverse(lo)
        assert ends==set(exits),(lo,hi,ends,exits)
        result.append({'first':lo,'last':hi,'exits':sorted(ends),'max_steps':length})
    return result
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('program',type=Path)
p.add_argument('blocks',type=Path)
args=p.parse_args()
src=args.program.read_text()
partition=intervals(args.blocks.read_text())
assert len(partition)==22
both=[]
for m in ('0','1'):
    ops=graph(src.replace('(if tour then 1 else 0)',m))
    assert len(ops)==217
    both.append(costs(ops,partition))
assert both[0]==both[1]
print(json.dumps({'program_sha256':sha256(args.program.read_bytes()).hexdigest(),
   'partition_sha256':sha256(args.blocks.read_bytes()).hexdigest(),
   'modes_checked':2,'instructions_per_mode':217,'intervals':both[0]},indent=2))
