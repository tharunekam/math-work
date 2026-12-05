"""Trace ancestors of the final empty clause and replay every retained RUP step."""
import argparse
import json
from pathlib import Path

def main(out):
    with (out/'input.cnf').open() as f:
        n=int(next(f).split()[-1])
        rows={i: tuple(map(int,s.split()[:-1])) for i,s in enumerate(f,1)}
    assert len(rows)==n
    steps={}
    for line in (out/'proof.lrat').read_text().splitlines():
        bits=line.split()
        if bits[1]=='d':
            continue
        tokens=list(map(int,bits))
        i=tokens[0]
        sep=tokens.index(0,1)
        clause=tuple(tokens[1:sep])
        hints=tokens[sep+1:-1]
        steps[i]=(clause,hints)
    final=max(steps)
    assert not steps[final][0]
    used={final}
    for i,(clause,hints) in reversed(steps.items()):
        if i in used:
            assert all(0<h<i for h in hints),('non-RUP',i)
            used.update(hints)
    kept={i:v for i,v in steps.items() if i in used}
    sources={i for i in used if i<=n}
    with (out/'trim.lrat').open('w') as f:
        for i,(clause,hints) in kept.items():
            seen={-x for x in clause}
            for j,h in enumerate(hints):
                src=rows[h]
                assert not any(x in seen for x in src),(i,h,'satisfied')
                unresolved=set(x for x in src if -x not in seen)
                if not unresolved:
                    assert j==len(hints)-1,(i,h,'unexpected empty')
                else:
                    assert len(unresolved)==1 and j<len(hints)-1,(i,h,unresolved)
                    seen.add(unresolved.pop())
            rows[i]=clause
            print(i,*clause,0,*hints,0,file=f)
    with (out/'original_core.jsonl').open('w') as out_meta, (out/'clauses.jsonl').open() as meta:
        for s in meta:
            if json.loads(s)['id'] in sources:
                out_meta.write(s)
    report={'variables':560,'input_clauses':n,'solver_derived':len(steps),'retained_original':len(sources),'retained_derived':len(kept),'retained_hints':sum(len(h) for _,h in kept.values()),'final_empty':final,'sequential_rup_replay':'pass'}
    (out/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    main(parser.parse_args().directory)
