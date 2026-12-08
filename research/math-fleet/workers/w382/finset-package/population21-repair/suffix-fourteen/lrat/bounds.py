"""Generate and check exact upper certificates for each physical rank-14 suffix."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import subprocess
import time

def make_cnf(suffix, target, front=0):
    assert 0 <= front < (1 << 22)
    fixed = (suffix << 22) | front
    clauses = []
    edges = set()
    for d in range(1,30):
        for a in range(90-3*d):
            row = tuple(a+d*i for i in range(4))
            if all(i>=45 or (fixed>>i)&1 for i in row):
                edges.add(tuple(-(i-44) for i in row if i>=45))
    clauses.extend(sorted(edges))
    variable = 45
    gate = {}
    def prop(i,k):
        if k==0: return True
        if k>i: return False
        return gate[i,k]
    def negate(x):
        return not x if type(x) is bool else -x
    def emit(*lits):
        if any(x is True for x in lits): return
        clauses.append(tuple(x for x in lits if x is not False))
    for i in range(1,46):
        for k in range(1,min(i,target)+1):
            variable += 1
            t=gate[i,k]=variable
            a,b=prop(i-1,k),prop(i-1,k-1)
            # t iff a OR (right[i] AND b). The first right coordinate has DIMACS variable 1.
            emit(-t,a,i)
            emit(-t,a,b)
            emit(negate(a),t)
            emit(-i,negate(b),t)
    emit(gate[45,target])
    return variable, clauses

def check_rup(clauses, proof):
    database={i+1:c for i,c in enumerate(clauses)}
    last=len(clauses)
    additions=hints=0
    empty=False
    for line in proof.splitlines():
        tok=line.split()
        if not tok: continue
        index=int(tok[0])
        if tok[1]==b'd':
            assert tok[-1]==b'0'
            for c in tok[2:-1]: del database[int(c)]
            continue
        assert index>last
        last=index
        body=list(map(int,tok[1:]))
        split=body.index(0)
        clause,refs=tuple(body[:split]),body[split+1:-1]
        assert body[-1]==0 and refs and min(refs)>0
        truth={abs(l):l<0 for l in clause}
        assert len(truth)==len(clause)
        for p,ref in enumerate(refs):
            unit=[]
            for lit in database[ref]:
                v=truth.get(abs(lit))
                if v is None: unit.append(lit)
                else: assert v!=(lit>0), (index,ref)
            if len(unit)==0:
                assert p+1==len(refs)
                break
            assert len(unit)==1 and p+1<len(refs)
            lit=unit[0]; truth[abs(lit)]=lit>0
        database[index]=clause
        empty |= not clause
        additions+=1; hints+=len(refs)
    assert empty
    return additions, hints

def main():
    p=argparse.ArgumentParser()
    p.add_argument('solver')
    p.add_argument('numerical_receipt',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    rows=[]
    for r in json.loads(a.numerical_receipt.read_bytes())['rows']:
        s,m,w=(r[key] for key in ('suffix','max_right','right_witness'))
        assert s.bit_count()==14 and w.bit_count()==m and w < 1<<45
        occupancy=(s<<22)|(w<<45)
        assert not any(occupancy&(occupancy>>d)&(occupancy>>(2*d))&(occupancy>>(3*d)) for d in range(1,30))
        var,clauses=make_cnf(s,m+1)
        cnf=a.out/f'{s}.cnf'
        proof=a.out/f'{s}.lrat'
        dimacs=(f'p cnf {var} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()
        cnf.write_bytes(dimacs)
        start=time.monotonic()
        result=subprocess.run([a.solver,'--plain','--lrat','--no-binary',str(cnf),str(proof)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
        if result.returncode!=20: raise ValueError(result.stdout[-1500:])
        raw=proof.read_bytes()
        n,h=check_rup(clauses,raw)
        rows.append(dict(suffix=s, maximum=m, witness=w, variables=var, original_clauses=len(clauses),cnf_sha256=sha256(dimacs).hexdigest(),proof_sha256=sha256(raw).hexdigest(),proof_bytes=len(raw),learned=n,propagations=h))
        print(s,m,n,h,len(raw),round(time.monotonic()-start,2),flush=True)
        (a.out/'verified.json').write_text(json.dumps(rows,indent=2)+'\n')
    assert len(rows)==12
if __name__=='__main__':main()
