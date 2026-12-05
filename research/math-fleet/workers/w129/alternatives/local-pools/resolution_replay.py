"""Check pure-resolution evidence without using the LRAT-to-resolution translator.

Reconstruct all signed clauses in original 1040-variable coordinates. Each learned
clause is also emitted to the independent C LRAT checker against all original
geometric clauses. Only the output receipt is retained.
"""
from pathlib import Path
import argparse
import gzip
import hashlib
from itertools import combinations
import json
import subprocess
import tempfile


def audit(data,cnf,checker):
    with gzip.open(data,'rt') as f: packet=json.load(f)
    soup={256*a+16*b+c:i for i,(a,b,c) in enumerate(combinations(range(16),3),1)}
    for t in range(1,5):
        for a,b in combinations(range(16),2):
            soup[4096+256*t+16*a+b]=1+len(soup)
    variables=[soup[v] for v in packet['physical']]
    original_lines=cnf.read_text().splitlines()
    assert original_lines[0]=='p cnf 1040 35751' and len(original_lines)==35752
    originals={frozenset(map(int,row.split()[:-1])):i for i,row in enumerate(original_lines[1:],1)}
    rows=[]; c_ids=[]
    for vs in packet['inputs']:
        signed=frozenset(variables[v//2]*(1 if v%2 else -1) for v in vs)
        assert signed in originals
        rows.append(signed)
        c_ids.append(originals[signed])
    n=len(rows)
    res_count=0
    with tempfile.TemporaryDirectory(dir=data.parent) as temp:
        lrat=Path(temp)/'converted.lrat'
        with lrat.open('w') as f:
            for k,chain in enumerate(packet['chains'],35752):
                assert chain and all(0<=j<len(rows) for j in chain)
                clause=rows[chain[0]]
                for j in chain[1:]:
                    right=rows[j]
                    overlap={x for x in clause if -x in right}
                    assert len(overlap)==1
                    pivot=next(iter(overlap))
                    clause=(clause-{pivot}) | (right-{-pivot})
                    res_count+=1
                assert all(-x not in clause for x in clause)
                print(k,*sorted(clause),0,*(c_ids[q] for q in reversed(chain)),0,file=f)
                c_ids.append(k);rows.append(clause)
        assert not rows[-1]
        proc=subprocess.run([str(checker.resolve()),str(cnf.resolve()),str(lrat.resolve())],check=True,capture_output=True,text=True)
        assert 'VERIFIED' in proc.stdout
        return {'archive_sha256':hashlib.sha256(data.read_bytes()).hexdigest(),
                'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),
                'original_inputs':35751,'used_inputs':n,'learned':len(rows)-n,
                'resolution_steps':res_count,'reconstructed_lrat_sha256':hashlib.sha256(lrat.read_bytes()).hexdigest(),
                'lrat_check_exit':proc.returncode,'lrat_check_stdout':proc.stdout,
                'lean_checked':False}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for a in ['data','cnf','checker','receipt']:p.add_argument(a,type=Path)
    a=p.parse_args();report=audit(a.data,a.cnf,a.checker)
    a.receipt.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
