"""Encode rooted radius-four balls of order at most ten using 21 Boolean edge variables."""
from itertools import combinations, permutations
from pathlib import Path
import hashlib, json, subprocess, sys

def model(triangle):
    n = 10
    edge = lambda x,y: (min(x,y),max(x,y))
    variables = {p:i+1 for i,p in enumerate(combinations(range(3,10),2))}
    stem = {(0,1),(0,2)}
    if triangle:
        stem.update([(1,2),(1,3),(2,4)])
        front = (3,4)
    else:
        stem.update([(1,3),(1,4),(2,5),(2,6)])
        front = (3,4,5,6)
    clauses = {}
    def record(literals, proof):
        key = tuple(sorted(set(literals)))
        assert not any(-q in key for q in key)
        if key not in clauses:
            clauses[key] = proof
    for x in front:
        others = [v for v in range(3,n) if v != x]
        for omitted in others:
            selected = [v for v in others if v != omitted]
            record([variables[edge(x,v)] for v in selected], ['front',x,omitted])
    for x in range(3,n):
        if x in front:
            continue
        for f in front:
            for omitted in range(3,n):
                if omitted in (f,x):
                    continue
                selected = [v for v in range(3,n) if v not in (x,f,omitted)]
                record([-variables[edge(x,f)]]+[variables[edge(x,v)] for v in selected],
                       ['outer',x,f,omitted])
    for k in (4,8):
        for subset in combinations(range(n),k):
            for tail in permutations(subset[1:]):
                if tail[0] >= tail[-1]:
                    continue
                ring = (subset[0],) + tail
                edges = [edge(ring[i],ring[(i+1)%k]) for i in range(k)]
                if all(e in stem or e in variables for e in edges):
                    record([-variables[e] for e in edges if e in variables],['ring',*ring])
    return variables,clauses

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check_proof(clauses,trace):
    """Independently replay the ordered reverse unit propagation certificate."""
    active = {i+1:tuple(c) for i,c in enumerate(clauses)}
    steps = {}
    last = None
    for raw in trace.splitlines():
        fields = raw.split()
        if fields[1] == 'd':
            for hint in fields[2:-1]:
                active.pop(int(hint),None)
            continue
        values = list(map(int,fields))
        idx = values[0]
        sep = values.index(0)
        c = tuple(values[1:sep])
        hints = values[sep+1:-1]
        assert values[-1]==0 and all(h>0 for h in hints), (idx, hints)
        true = set(-x for x in c)
        clash = False
        for count,h in enumerate(hints):
            assert h in active
            d = active[h]
            assert not any(lit in true for lit in d), (idx,h,d)
            left = [lit for lit in d if -lit not in true]
            if not left:
                assert count+1 == len(hints)
                clash = True
            else:
                assert len(left)==1, (idx,h,left)
                true.add(left[0])
        assert clash and idx not in active
        active[idx]=c
        steps[idx]=(c,hints)
        last=idx
    assert last is not None and active[last]==()
    need={last}
    for i in reversed(steps):
        if i in need:
            need.update(steps[i][1])
    return steps,need

def run(triangle, directory, solver):
    variables, clauses = model(triangle)
    directory.mkdir(parents=True,exist_ok=True)
    ordered=list(clauses)
    cnf = f'p cnf {len(variables)} {len(ordered)}\n'+''.join(
        ' '.join(map(str,c))+' 0\n' for c in ordered)
    prefix = 'triangle' if triangle else 'open'
    infile = directory/(prefix+'.cnf')
    infile.write_text(cnf)
    outfile=directory/(prefix+'.lrat')
    cmd=[str(solver),'-q','--lrat','--no-binary','--no-elim','--no-block',str(infile),str(outfile)]
    result=subprocess.run(cmd,capture_output=True)
    assert result.returncode==20 and b'UNSATISFIABLE' in result.stdout,(result.returncode,result.stdout,result.stderr)
    raw=outfile.read_bytes()
    steps,needed=check_proof(ordered,raw.decode())
    originals=[i for i in range(1,len(ordered)+1) if i in needed]
    derived=[i for i in steps if i in needed]
    mapping={i:j+1 for j,i in enumerate(originals+derived)}
    explanation=[clauses[ordered[i-1]] for i in originals]
    reduced=[{'clause':list(steps[i][0]),'hints':[mapping[h] for h in steps[i][1]]} for i in derived]
    compact=json.dumps({'triangle':triangle,'rules':explanation,'steps':reduced},separators=(',',':'))+'\n'
    (directory/(prefix+'-core.json')).write_text(compact)
    print(json.dumps(dict(triangle=triangle,variables=len(variables),clauses=len(ordered),
        inputs_used=len(originals),derived=len(steps),derived_used=len(derived),
        used_rule_types={k:sum(r[0]==k for r in explanation) for k in ('front','outer','ring')},
        core_bytes=len(compact.encode()),core_sha256=sha(compact.encode()),lrat_bytes=len(raw),
        lrat_sha256=sha(raw),cnf_sha256=sha(cnf.encode()),returncode=result.returncode)),flush=True)
if __name__=='__main__':
    for tri in (False,True): run(tri,Path(sys.argv[1]),Path(sys.argv[2]))
