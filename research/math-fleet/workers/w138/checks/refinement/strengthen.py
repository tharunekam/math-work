"""Shrink RUP clauses to the assumptions used by their conflicts and substitute prior subclauses."""
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import sys
from recore import SOURCE, SEED, RESULTS, metrics, parse_row, replay


def bit(lit):
    return 1 << (2*(abs(lit)-1)+int(lit<0))


def main():
    supplied=Path(sys.argv[1]) if len(sys.argv)>1 else SEED
    tag=sys.argv[2] if len(sys.argv)>2 else 'original'
    target=RESULTS/('strength-'+tag)
    target.mkdir(exist_ok=True,parents=True)
    input_rows=[tuple(map(int,s.split()[:-1])) for s in SOURCE.read_text().splitlines()[1:]]
    initial=gzip.decompress(supplied.read_bytes()).decode()
    used, prior_refs, prior_rows=metrics(initial,len(input_rows))
    freq=Counter(l for c in input_rows for l in c)
    anchors=defaultdict(list)
    db={}
    def add(i,c):
        db[i]=c
        if c:
            lit=min(c,key=lambda x:freq[x])
            anchors[lit].append((len(c),sum(bit(l) for l in set(c)),i))
    def subsuming(c):
        comp=~sum(bit(l) for l in set(c))
        best=None
        for l in c:
            for n,mask,idx in anchors[l]:
                if n<=len(c) and (best is None or n<best[0]) and not (mask & comp):
                    best=n,idx
        return best[1] if best is not None else None
    for i,c in enumerate(input_rows,1):add(i,c)
    alias={}
    shrunk=discarded=total_before=total_after=0
    raw=target/'reduced.lrat'
    with raw.open('w') as out:
        for line in initial.splitlines():
            i,cl,hints=parse_row(line)
            total_before+=len(cl)
            other=subsuming(cl)
            if other is not None:
                alias[i]=other
                discarded+=1
                continue
            # An assignment remembers just its direct parent clause or the original assumed literal.
            val={abs(x):(x<0,0,x) for x in cl}
            antecedents={}
            assumption_used={}
            for old in hints:
                h=alias.get(old,old)
                reason=db[h]
                opened=[]
                parents=[]
                assumptions=set()
                satisfied=False
                for t in reason:
                    x=val.get(abs(t))
                    if x is None:opened.append(t)
                    elif x[0]==(t>0):
                        satisfied=True
                        break
                    elif x[1]:parents.append(x[1])
                    else:assumptions.add(x[2])
                if satisfied:continue
                assert len(opened)<=1,(i,h,opened)
                antecedents[h]=parents
                assumption_used[h]=assumptions
                if not opened:break
                t=opened[0]
                val[abs(t)]=(t>0,h,0)
            else:raise ValueError(('no conflict',i))
            want=set()
            roots=set()
            stack=[h]
            while stack:
                j=stack.pop()
                if j in want:continue
                want.add(j)
                roots.update(assumption_used[j])
                stack.extend(antecedents[j])
            smaller=tuple(l for l in cl if l in roots)
            parents=[j for j in antecedents if j in want]
            if len(smaller)<len(cl):shrunk+=1
            other=subsuming(smaller) if smaller!=tuple(cl) and smaller else None
            if other is not None:
                alias[i]=other
                discarded+=1
                continue
            add(i,smaller)
            total_after+=len(smaller)
            print(i,*smaller,0,*parents,0,file=out)
            if not smaller:break
    final=target/'checked.lrat'
    replay(SOURCE,raw,final)
    output=final.read_bytes()
    used2,refs,steps=metrics(output.decode(),len(input_rows))
    encoded=gzip.compress(output,compresslevel=6,mtime=0)
    (target/'verified.lrat.gz').write_bytes(encoded)
    record=dict(input_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),parent_sha256=hashlib.sha256(initial.encode()).hexdigest(),
                prior_inputs=len(used),prior_hints=prior_refs,prior_rows=prior_rows,trimmed_rows=shrunk,subsumed=discarded,
                inspected_prior_literals=total_before,literals_retained_before_cone=total_after,used_inputs=len(used2),hints=refs,learned_rows=steps,
                compressed_bytes=len(encoded),certificate_sha256=hashlib.sha256(output).hexdigest(),gzip_sha256=hashlib.sha256(encoded).hexdigest())
    (target/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
    raw.unlink()
    final.unlink()


if __name__=='__main__':
    main()
