"""Rebuild an UNSAT encoding, emit its DRUP proof, verify with drat-trim."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver
from search import pool_for


def certify(result, destination, checker):
    data=json.loads(result.read_text())
    assert data['verdict']=='sample_unsat'
    t,d=data['period'],data['degree']
    factors,pool=pool_for(t,d)
    assert sorted(factors)==data['complete_prime_pool']
    clauses=[]
    choices=[]
    top=0
    for prime in pool:
        mapping={}
        for value in prime['allowed']:
            top+=1
            mapping[value]=top
        if len(mapping)>1:
            encoding=CardEnc.atmost(list(mapping.values()),bound=1,top_id=top,encoding=EncType.seqcounter)
            top=encoding.nv
            clauses.extend(encoding.clauses)
        clauses.append(list(mapping.values()))
        choices.append(mapping)
    for k,l in data['rows']:
        assert 0<=k<t and 0<=l<t
        from math import gcd
        odd=d
        while odd%2==0: odd//=2
        assert gcd(gcd(k,l),odd)==1
        assert not(d%4==0 and k%4==2 and l%4==0)
        cl=[]
        for p,lookup in zip(pool,choices):
            residue=(p['a']*k+p['b']*l)%p['order']
            if residue in lookup: cl.append(lookup[residue])
        clauses.append(cl)
    assert len(clauses)==data['clauses'] and top==data['variables']
    destination.mkdir(exist_ok=True,parents=True)
    cnf=destination/'input.cnf'; proof=destination/'proof.drat'
    CNF(from_clauses=clauses).to_file(str(cnf))
    with Solver(name='g4',bootstrap_with=clauses,with_proof=True) as solver:
        assert not solver.solve()
        proof.write_text('\n'.join(solver.get_proof())+'\n')
    command=[str(checker),str(cnf),str(proof)]
    verify=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=verify.stdout.decode(errors='replace').replace('\r','\n')
    lines={row.strip() for row in log.splitlines()}
    # This pinned drat-trim returns 1 on a contradiction already found by its
    # input parser; its explicit trivial-UNSAT/VERIFIED verdict disambiguates it.
    accepted_exit=(verify.returncode==0 or
                   (verify.returncode==1 and 'c trivial UNSAT' in lines))
    if not accepted_exit or 's VERIFIED' not in lines: raise RuntimeError(log)
    (destination/'drat-trim.txt').write_text(log)
    marker={'period':t,'degree':d,'case':data['verdict'],'rows':len(data['rows']),
            'input_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),
            'proof_sha256':hashlib.sha256(proof.read_bytes()).hexdigest(),
            'exit_status':verify.returncode,'checker_verdict':'s VERIFIED'}
    (destination/'receipt.json').write_text(json.dumps(marker,indent=2)+'\n')
    print(json.dumps(marker),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('result',type=Path)
    parser.add_argument('destination',type=Path)
    parser.add_argument('checker',type=Path)
    opts=parser.parse_args()
    certify(opts.result,opts.destination,opts.checker.resolve())
