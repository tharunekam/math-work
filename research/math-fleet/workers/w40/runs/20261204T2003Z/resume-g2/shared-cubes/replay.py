"""Independently check each cube consequence using ordered original clauses. Then merge pair seeds."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
for name in ['cnf','inputs','trace','assumptions','trees','cores','output']:
    parser.add_argument(name,type=Path)
args=parser.parse_args()
rows=[tuple(map(int,line.split()[:-1])) for line in args.cnf.read_text().splitlines() if line and line[0] not in 'cp']
cubes={k:set(map(int,v)) for k,*v in (line.split() for line in args.inputs.read_text().splitlines())}
closures={};counts=Counter();closed=set();given=None

def check_row(index,known):
    row=rows[index]
    assert not any(x in known for x in row)
    possible=[x for x in row if -x not in known]
    assert len(possible)<=1
    return possible

for line in args.trace.read_text().splitlines():
    command,*fields=line.split()
    if command=='C':
        assert given is None
        label=fields[0];given=set(map(int,fields[1:]));assert given==cubes[label]
        assert label not in closures
    elif command=='E':
        assert given is not None
        closures[label]=given;given=None
    elif command=='U':
        lit,index=map(int,fields);assert check_row(index,given)==[lit] and -lit not in given
        given.add(lit);counts['propagated']+=1
    elif command=='F':
        lit,*indices=map(int,fields);assert lit not in given and -lit not in given and indices
        temp=given|{-lit}
        for j in indices[:-1]:
            unit,=check_row(j,temp);temp.add(unit)
        assert check_row(indices[-1],temp)==[]
        given.add(lit);counts['failed_literals']+=1;counts['probe_steps']+=len(indices)
    elif command=='X':
        j,=map(int,fields);assert check_row(j,given)==[]
        closed.add(label)
    else:raise ValueError(command)
assert given is None and set(closures)==set(cubes)
args.output.mkdir(exist_ok=True,parents=True)
augmented=[];indexed=[];trivial=[]
for i,(initial,tree,core) in enumerate(zip(args.assumptions.read_text().splitlines(),args.trees.read_text().splitlines(),args.cores.read_text().splitlines(),strict=True)):
    n,m,*initial_lits=initial.split()
    assert tree.split()[:2]==[n,m]
    a,b='L'+n,'R'+m
    assert cubes[a]|cubes[b]==set(map(int,initial_lits))
    combined=closures[a]|closures[b]
    if a in closed or b in closed:counts['with_closed_cube']+=1
    if any(-l in combined for l in combined):
        counts['opposite_seed']+=1;trivial.append(i)
    augmented.append(n+' '+m+' '+' '.join(map(str,sorted(combined))))
    indexed.append(n+' '+m+' 0 0 '+core)
for name,lines in [('seeds.txt',augmented),('tagged-cores.txt',indexed)]:
    (args.output/name).write_text('\n'.join(lines)+'\n')
counts.update(cubes=len(closures),closed_cubes=len(closed),pairs=len(augmented))
record={'inputs':{p.name:sha256(p.read_bytes()).hexdigest() for p in [args.cnf,args.inputs,args.trace,args.assumptions,args.trees,args.cores]},'counts':dict(counts),'closed':sorted(closed),'immediate_pair_conflicts':trivial}
(args.output/'summary.json').write_text(json.dumps(record,indent=2)+'\n')
print(counts)
