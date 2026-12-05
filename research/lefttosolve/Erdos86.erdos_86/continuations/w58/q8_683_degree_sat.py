"""One resource-limited Q8 witness search with a prescribed empty square."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import resource
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic


SECONDS = 120
CONFLICTS = 150000
MEMORY = 384 << 20


def cube():
    edges = [(x,x | (1 << i)) for i in range(8) for x in range(256) if not x & (1 << i)]
    index = {edge:k for k,edge in enumerate(edges,1)}
    incident = [[] for _ in range(256)]
    for (x,y), k in index.items():
        incident[x].append(k)
        incident[y].append(k)
    faces = []
    for i,j in combinations(range(8),2):
        for x in range(256):
            if x & ((1 << i) | (1 << j)):
                continue
            a,b = x | (1 << i), x | (1 << j)
            faces.append(tuple(index[e] for e in [(x,a),(x,b),(a,a|b),(b,a|b)]))
    return index,incident,faces


def network(size):
    """Compare-exchanges for a descending bitonic sorting network; True denotes max first."""
    span = 2
    while span <= size:
        step = span // 2
        while step:
            for i in range(size):
                j = i ^ step
                if j > i:
                    yield i,j,not (i & span)
            step //= 2
        span *= 2


def encoding():
    index,incident,faces = cube()
    clauses = [tuple(-v for v in face) for face in faces]
    clauses.extend([(-x,) for x in faces[0]])
    assert faces[0] == tuple(index[e] for e in [(0,1),(0,2),(1,3),(2,3)])
    variables = len(index)
    highs = [[],[]]
    for x, star in enumerate(incident):
        # Positive four-subsets enforce degree ≥ 5; negative seven-subsets enforce degree ≤ 6.
        clauses.extend(combinations(star,4))
        clauses.extend(tuple(-e for e in s) for s in combinations(star,7))
        variables += 1
        high = variables
        highs[x.bit_count()%2].append(high)
        clauses.extend((-high,*s) for s in combinations(star,3))
        clauses.extend((high,*(-e for e in s)) for s in combinations(star,6))
    for shore in highs:
        a = list(shore)
        for i,j,descending in network(len(a)):
            u,v = a[i],a[j]
            hi,lo = variables+1,variables+2
            variables += 2
            clauses.extend([(-u,hi),(-v,hi),(u,v,-hi),(u,-lo),(v,-lo),(-u,-v,lo)])
            a[i],a[j] = (hi,lo) if descending else (lo,hi)
        clauses.extend([(a[42],),(-a[43],)])
    # Sort the four-bit column of incidences at 0,1,2,3 on external axes.
    # All six outside directions can be permuted without moving the marked square.
    columns = [[index[x, x | (1 << i)] for x in range(4)] for i in range(2,8)]
    def forbid(column, bits):
        return tuple(-v if (bits >> i) & 1 else v for i,v in enumerate(column))
    for c,d in zip(columns,columns[1:]):
        for first in range(16):
            for second in range(first+1,16):
                clauses.append(forbid(c,first)+forbid(d,second))
    return variables,clauses


def verify_model(output, clauses, variables):
    assignment = {}
    for line in output.splitlines():
        if not line.startswith('v '):
            continue
        for word in line.split()[1:]:
            v = int(word)
            if v:
                if abs(v) in assignment and assignment[abs(v)] != (v>0):
                    raise ValueError('contradictory assignment')
                assignment[abs(v)] = v>0
    if set(assignment) != set(range(1,variables+1)):
        raise ValueError('incomplete model')
    if not all(any(assignment[abs(a)] == (a>0) for a in clause) for clause in clauses):
        raise ValueError('violated CNF clause')
    index,incident,faces = cube()
    chosen = {edge for edge, i in index.items() if assignment[i]}
    degree = Counter(v for edge in chosen for v in edge)
    # Independent traversal reconstructs face endpoints without the CNF literal table.
    profile = Counter()
    for x in range(256):
        for y,z in combinations([x | (1 << i) for i in range(8) if not x & (1 << i)],2):
            profile[sum(edge in chosen for edge in [(x,y),(x,z),(y,y|z),(z,y|z)])] += 1
    if (len(chosen) != 683 or len(degree) != 256 or set(degree.values()) != {5,6}
            or profile[4] or sum(profile.values()) != 1792
            or any(edge in chosen for edge in [(0,1),(0,2),(1,3),(2,3)])):
        raise ValueError('graph failed direct validation')
    mask = sum(1 << (index[e]-1) for e in chosen)
    return dict(mask=format(mask,'0256x'),degree_histogram=dict(Counter(degree.values())),
                face_histogram=[profile[i] for i in range(5)])


def limits():
    resource.setrlimit(resource.RLIMIT_AS,(MEMORY,MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU,(SECONDS+4,SECONDS+5))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('solver', type=Path)
    args = cli.parse_args()
    binary = args.solver.resolve()
    variables,clauses = encoding()
    text = (f'p cnf {variables} {len(clauses)}\n' +
            ''.join(' '.join(map(str,clause))+' 0\n' for clause in clauses)).encode('ascii')
    if len(text) >= (6 << 20):
        raise ValueError('DIMACS exceeded scratch bound')
    options = ['--sat','--seed=86','-t',str(SECONDS),'-c',str(CONFLICTS)]
    receipt = dict(solver_version=subprocess.check_output([str(binary),'--version'],text=True).strip(),
                   solver_sha256=sha256(binary.read_bytes()).hexdigest(),
                   options=options, outer_timeout_seconds=SECONDS+10, child_address_space_bytes=MEMORY,
                   variables=variables, clauses=len(clauses), dimacs_bytes=len(text),
                   dimacs_sha256=sha256(text).hexdigest())
    with TemporaryDirectory(dir=Path(__file__).resolve().parent) as d:
        filename=Path(d)/'q8.cnf'
        filename.write_bytes(text)
        start=monotonic()
        try:
            p=subprocess.run([str(binary),*options,filename],stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,text=True,timeout=SECONDS+10,preexec_fn=limits)
            rc,out=p.returncode,p.stdout
        except subprocess.TimeoutExpired as err:
            rc,out=None,(err.stdout or b'').decode()
    receipt['elapsed_seconds']=round(monotonic()-start,3)
    receipt['exit_code']=rc
    receipt['verdict_lines']=[l for l in out.splitlines() if l.startswith('s ')]
    receipt['statistics']=[l.strip() for l in out.splitlines()
                           if re.match(r'^c (?:conflicts:|decisions:|propagations:|maximum resident set size)',l)]
    if rc==10:
        receipt['model']=verify_model(out,clauses,variables)
        receipt['outcome']='SAT_MODEL_CHECKED'
    elif rc==20:
        receipt['outcome']='UNSAT_REPORTED_WITHOUT_CERTIFICATE'
    elif rc in (0,None):
        # CaDiCaL also returns zero at a conflict limit without an s line.
        receipt['outcome']='UNKNOWN'
        if not receipt['verdict_lines']:
            receipt['tail']=out.splitlines()[-12:]
    else:
        receipt['outcome']='SOLVER_ERROR'
        receipt['tail']=out.splitlines()[-12:]
    print(json.dumps(receipt,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
