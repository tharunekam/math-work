"""Strengthen LRAT rows by extracting the conflict's exact assumptions and reusing subsuming rows."""
from collections import defaultdict
from gzip import open as gzopen
from hashlib import sha256
from pathlib import Path
import argparse
import json

from central_search import HERE, PARENT, SPLIT, formula
from core_minimize import encode_trace, evaluate
from certify import replay


def strengthen(claim, hints, database):
    if len(set(claim))!=len(claim) or any(-z in claim for z in claim):
        raise ValueError('duplicated or complementary assumption')
    reasons=dict.fromkeys(claim,None)
    parents={}
    for ref in hints:
        clause=database[ref]
        if any(-lit in reasons for lit in clause):
            continue
        free=[lit for lit in clause if lit not in reasons]
        if len(free)>1:
            raise ValueError(('non-unit',ref,free))
        parents[ref]=tuple((lit,reasons[lit]) for lit in clause if lit in reasons)
        if not free:
            break
        reasons[-free[0]]=ref
    else:
        raise ValueError('missing conflict')
    used=set()
    inputs=set()
    work=[ref]
    while work:
        i=work.pop()
        if i in used:
            continue
        used.add(i)
        for lit,cause in parents[i]:
            if cause is None:
                inputs.add(lit)
            else:
                work.append(cause)
    return tuple(lit for lit in claim if lit in inputs),tuple(i for i in parents if i in used)


def main(case, input_path):
    _,_,rows,data=formula(SPLIT if case else PARENT,case or 2)
    db={i:cl for i,(_,cl) in enumerate(rows,1)}
    sizes={i:len(cl) for i,cl in db.items()}
    index=defaultdict(list)
    def register(i):
        c=db[i]
        if c:
            pivot=min(c,key=lambda x:len(index[x]))
            index[pivot].append(i)
    for i in db:
        register(i)
    defined={}
    alias={}
    improvements=0
    before=after=0
    final=None
    with gzopen(input_path,'rb') as trace:
        for ln in trace:
            ns=list(map(int,ln.split()))
            at=ns.index(0,1)
            i=ns[0]
            if ns[-1]!=0 or not i>len(rows) or i in db or i in alias:
                raise ValueError(('bad input',i))
            claim=tuple(ns[1:at])
            parents=tuple(dict.fromkeys(alias.get(x,x) for x in ns[at+1:-1]))
            reduced,small=strengthen(claim,parents,db)
            before+=len(claim)
            after+=len(reduced)
            improvements+=int(claim!=reduced)
            # A subset is an independently valid replacement wherever the original clause appeared.
            c=set(reduced)
            match=next((j for lit in reduced for j in index[lit]
                        if sizes[j]<=len(c) and c.issuperset(db[j])),None)
            if match is not None:
                alias[i]=match
                continue
            checked=replay(reduced,small,db)
            if len(checked)!=len(small):
                raise ValueError(('unpruned dependency',i))
            db[i]=reduced
            sizes[i]=len(reduced)
            defined[i]=small
            if not reduced:
                final=i
                break
            register(i)
    if final is None:
        raise ValueError('no empty clause')
    needed=set()
    work=[final]
    while work:
        i=work.pop()
        if i not in needed:
            needed.add(i)
            work.extend(defined.get(i,()))
    src=sorted(i for i in needed if i<=len(rows))
    steps=[(i,db[i],defined[i]) for i in sorted(needed) if i>len(rows)]
    # A fresh replay sees only the exported ancestry in the original coordinates.
    fresh={i:rows[i-1][1] for i in src}
    for i,c,h in steps:
        replay(c,h,fresh)
        fresh[i]=c
    label=f'H{case}' if case else 'parent'
    target=HERE/(label+'-strong.lrat.gz')
    encoded,info=encode_trace(steps)
    tmp=target.with_suffix('.tmp')
    tmp.write_bytes(encoded)
    if sha256(tmp.read_bytes()).hexdigest()!=info['gzip_sha256']:
        raise ValueError('archive readback')
    tmp.replace(target)
    report=dict(case=case,cnf_sha256=sha256(data).hexdigest(),
                source_sha256=sha256(input_path.read_bytes()).hexdigest(),rows_strengthened=improvements,
                rows_subsumed=len(alias),input_learned_literals=before,output_learned_literals_before_pruning=after,
                final=final,**evaluate(src,steps),**info)
    target.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('case',type=int,choices=range(4))
    parser.add_argument('path',type=Path)
    args=parser.parse_args()
    main(args.case,args.path)
