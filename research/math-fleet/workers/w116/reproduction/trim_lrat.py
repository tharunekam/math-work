"""Trace the empty clause and replay only its dependencies against the original CNF."""
import argparse,json
from pathlib import Path

def main(out):
    lines=(out/'proof.lrat').read_bytes().splitlines()
    used=set();kept=set();final=None;steps=0
    for line in reversed(lines):
        first,more=line.split(None,1)
        if more.startswith(b'd '):continue
        steps+=1;i=int(first)
        if final is None:
            final=i;used.add(i);assert more.startswith(b'0 ')
        if i not in used:continue
        xs=list(map(int,more.split()));s=xs.index(0);hs=xs[s+1:-1]
        assert hs and xs[-1]==0 and all(0<h<i for h in hs)
        kept.add(i);used.update(hs)
    assert final is not None
    rows={}
    with (out/'input.cnf').open() as f:
        n=int(next(f).split()[-1]);sources={i for i in used if i<=n}
        for i,s in enumerate(f,1):
            if i in sources:rows[i]=tuple(map(int,s.split()[:-1]))
        assert i==n and set(rows)==sources
    count=0
    with (out/'trim.lrat').open('w') as dest:
        for line in lines:
            first,more=line.split(None,1);i=int(first)
            if more.startswith(b'd ') or i not in kept:continue
            xs=list(map(int,more.split()));s=xs.index(0);clause=xs[:s];hs=xs[s+1:-1];seen={-v for v in clause}
            for k,h in enumerate(hs):
                src=rows[h];assert not any(x in seen for x in src)
                left={x for x in src if -x not in seen}
                if left:
                    assert len(left)==1 and k+1<len(hs);seen.add(left.pop())
                else:assert k+1==len(hs)
            rows[i]=clause;count+=len(hs);print(i,*clause,0,*hs,0,file=dest)
    assert not rows[final]
    with (out/'original_core.jsonl').open('w') as dest,(out/'clauses.jsonl').open() as meta:
        for i,s in enumerate(meta,1):
            if i in sources:
                assert json.loads(s)['id']==i;dest.write(s)
    report=dict(variables=560,input_clauses=n,solver_derived=steps,retained_original=len(sources),retained_derived=len(kept),retained_hints=count,final_empty=final,sequential_rup_replay='pass')
    (out/'verification.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory',type=Path);main(p.parse_args().directory)
