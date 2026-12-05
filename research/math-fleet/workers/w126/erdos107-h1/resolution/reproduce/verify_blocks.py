"""Check the emitted block-frontier values using only certified earlier block boundaries."""
from argparse import ArgumentParser
import json,re
from pathlib import Path
from verify_direct import verify,original,ordered,encode,resolve,chunks,rule_rows,TAUT
def blocks(path,cnf,trace,check):
    j=verify(path,cnf,trace,check)
    s=path.read_text();ids,_,lits,b=original(cnf,trace);n=len(ids)-b
    words=chunks(s,'frontier',n,96);parents=ordered(s,n)
    points=[tuple(map(int,z)) for z in re.findall(r'theorem block\d+ : W126Blocks\.checked (\d+) (\d+) expected parents = true',s)]
    width=int(re.search(r'decodeFrontier k \(w >>> (\d+)\)',s)[1]);depth=int(re.search(r'if w = 0 then W134Resolution.taut else decodeFrontier (\d+) w',s)[1])
    expected=list(map(encode,rule_rows(s,b,cnf)));count=0
    cache_payload=0
    for w in words:
        if not w:expected.append(TAUT);continue
        out=[]
        for _ in range(depth):
            if w<=1:break
            out.append(w%(1<<width));w>>=width
        if w!=1:raise ValueError('Bad boundary encoding')
        expected.append(encode(out));count+=1
    finish=b;cross=0
    for start,length in points:
        if start!=finish:raise ValueError('Noncontiguous theorem sequence')
        local=[]
        def prior(i):
            nonlocal cross
            if i<start:
                if i>=b:
                    cross+=1
                    if not words[i-b]:raise ValueError('Missing cross-block antecedent')
                return expected[i]
            if i-start>=len(local):raise ValueError('Future block reference')
            return local[i-start]
        for idx in range(start,start+length):
            indices=parents[idx-b][::-1];r=prior(indices[0])
            for i in indices[1:]: r=resolve(r,prior(i))
            local.append(r)
            if expected[idx]!=TAUT and expected[idx]!=r:raise ValueError('Unproved explicit frontier')
            if encode(lits[idx])!=r:raise ValueError('Internal disagreement with original trace')
        finish+=length;cache_payload=max(cache_payload,sum((x.bit_length()+7)//8 for a in local for x in a))
    if finish!=len(ids) or expected[-1]!=(0,0): raise ValueError('Missing block or missing empty goal')
    return j|dict(blocks=len(points),max_block_rows=max(m for _,m in points),cross_block_parent_references=cross,stored_cross_block_clauses=count,max_local_coordinate_payload_bytes=cache_payload)
if __name__=='__main__':
    p=ArgumentParser()
    for f in ['source','cnf','trace','checker']:p.add_argument(f,type=Path)
    a=p.parse_args();print(json.dumps(blocks(a.source,a.cnf,a.trace,a.checker),indent=2))
