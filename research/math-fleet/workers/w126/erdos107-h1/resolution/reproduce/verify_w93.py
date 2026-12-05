"""Read the exact generated numeric tables, validate stored or derived literal lists and replay W93."""
from pathlib import Path
import re,json,sys
from verify_direct import verify,original,ordered,rule_rows,chunks,array,encode
def local_rows(s,count):
    first=array(s,'learnedA');second=array(s,'learnedB')
    words=chunks(s,'learned',count,64);rows=[]
    for j,w in enumerate(words):
        if w==0:rows.append(None);continue
        row=[]
        while w>1:
            if w%2==0:
                x=(first[j//256]>>(11*((w>>1)%32)))%2048;w>>=6
            elif w%4==1:
                x=(second[j//256]>>(11*((w>>2)%64)))%2048;w>>=8
            else:x=(w>>2)%2048;w>>=13
            row.append(x)
        if w!=1:raise ValueError('Invalid learned word terminator')
        rows.append(row)
    return rows

def verify_w93(src,cnf,trace,c):
    receipt=verify(src,cnf,trace,c)
    s=src.read_text();ids,_,raw,b=original(cnf,trace);rows=rule_rows(s,b,cnf)+local_rows(s,len(raw)-b)
    parents=ordered(s,len(raw)-b)
    chosen={i for i,c in enumerate(rows) if c is None}
    for i in chosen:
        if any(j in chosen for j in parents[i-b]):raise ValueError('Indirect omitted clause dependency')
        xs=[x for j in parents[i-b] for x in rows[j]];seen=set(xs)
        rows[i]=list(dict.fromkeys(v for v in xs if v^1 not in seen))
    if any(set(c)!=set(e) or len(c)!=len(set(c)) for c,e in zip(rows,raw)):raise ValueError('Stored or derived literal mismatch')
    consumed=0
    for off,steps in enumerate(parents):
        bound=b+off;mask=set(rows[bound])
        result=False
        for j in steps:
            if not j<bound:raise ValueError('Forward reference')
            consumed+=1;free=[v for v in rows[j] if v not in mask]
            if not free:result=True;break
            if len(free)!=1:break
            mask.add(free[0]^1)
        if not result:raise ValueError(f'W93 replay failed at {bound}')
    if rows[-1]:raise ValueError('Final clause is nonempty')
    return receipt|dict(omitted_learned_literals=len(chosen),max_omitted_dependency_depth=1,
      source_reconstructed_rows_equal=len(rows),exact_W93_RUP_steps=len(parents),w93_consumed_hints=consumed)
if __name__=='__main__':print(json.dumps(verify_w93(*map(Path,sys.argv[1:])),indent=2))
