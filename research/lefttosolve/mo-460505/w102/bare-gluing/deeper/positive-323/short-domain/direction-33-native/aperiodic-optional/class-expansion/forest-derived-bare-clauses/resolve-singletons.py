#!/usr/bin/env python3
"""Find signed singletons that imply an entire new physically refuted conjunction."""
import argparse
import importlib.util
import json
from collections import defaultdict
from pathlib import Path

spec=importlib.util.spec_from_file_location('clause_math',Path(__file__).with_name('mine-bare-clauses.py'))
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

def contained_after(candidate,bare,imp,clauses):
    stack=list(bare.items())+[candidate];actual={};chain={}
    while stack:
        d,t=stack.pop()
        for a in m.axes(d,t):
            if a in actual:
                if actual[a]!=t:return []
                continue
            actual[a]=t
            for d2,t2 in imp.get(a*m.N+t,()):
                chain.setdefault((d2,t2),(a,t))
                stack.append((d2,t2))
    return [i for i,clause in enumerate(clauses) if all(actual.get(d)==t for d,t in clause)]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['initial','mask','rules','clauses','output']:p.add_argument(key,type=Path)
    a=p.parse_args();bare=dict(tuple(map(int,l.split())) for l in a.initial.read_text().splitlines())
    prior=m.Prior(bare,a.mask.read_bytes(),a.rules.read_text())
    clauses=[json.loads(l)['extra_signed_families'] for l in a.clauses.read_text().splitlines()]
    possibilities={m.family(*divmod(source,m.N)) for source in prior.imp}
    possibilities|={m.family(d,t) for clause in clauses for d,t in clause}
    rejected=[]
    for cand in sorted(possibilities):
        if prior.conflict([cand]):continue
        hits=contained_after(cand,bare,prior.imp,clauses)
        if hits:rejected.append([*cand,hits])
    result={'tested_antecedent_families_and_clause_members':len(possibilities),'clause_count':len(clauses),'new_unary_via_signed_closure':rejected}
    a.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(result))
if __name__=='__main__':main()
