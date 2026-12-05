"""Audit every local W140 resolution computation with only its certified sparse inputs."""
from argparse import ArgumentParser
from pathlib import Path
import json,runpy,re,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'reproduce'))
from inputs import chunks,original
from pure_replay import TAUT,encode,recover,run
from verify_geometric_base import rule_rows

def verify(source,cnf,trace,checker,decoder):
    s=source.read_text();ids,_,lits,base=original(cnf,trace);n=len(lits)-base
    start,sets=runpy.run_path(str(decoder))['decode'](source)
    if start!=base:raise ValueError('Incorrect source boundary')
    full=run(cnf,trace,checker,sets,source)
    rank=chunks(s,'boundRank',(n+15)//16,64)
    nwords=sum((w%65536).bit_count() for w in rank)
    data=chunks(s,'boundWords',nwords,64)
    pop=int(re.search(r'def popSmall \(x : Nat\) := \((0x\w+) >>>',s)[1],0)
    def pc(k):return (pop>>(4*k))%16
    if not all(pc(k)==k.bit_count() for k in range(256)):raise ValueError('Bad cardinality byte table')
    width=int(re.search(r'decodeFrontier k \(w >>> (\d+)\)',s)[1]);depth=int(re.search(r'if w = 0 then W134Resolution.taut else decodeFrontier (\d+) w',s)[1])
    expected=list(map(encode,rule_rows(s,base,cnf)));present=set()
    for i in range(n):
        ix=rank[i//16];m=ix%65536;pos=i%16
        if (m>>pos)%2==0:expected.append(TAUT);continue
        lower=m%(1<<pos);w=data[(ix>>16)+pc(lower%256)+pc(lower//256)];l=[]
        for _ in range(depth):
            if w<=1:break
            l.append(w%(1<<width));w>>=width
        if w!=1:raise ValueError('Malformed boundary word')
        expected.append(encode(l));present.add(base+i)
    blocks=[tuple(map(int,z)) for z in re.findall(r'theorem block\d+ : W140Blocks\.checked (\d+) (\d+) expected parents = true',s)]
    cross=done=maximum=0
    for j,m in blocks:
        if j!=base+done:raise ValueError('Discontinuous scope')
        local=[]
        def get(i):
            nonlocal cross
            if i<j:
                if i>=base:
                    cross+=1
                    if i not in present:raise ValueError('Uncertified cross-block dependency')
                return expected[i]
            if i-j>=len(local):raise ValueError('Forward reference')
            return local[i-j]
        for i in range(j,j+m):
            r,_,_,_,_=recover(get,sets[i-base])
            if encode(lits[i])!=r:raise ValueError('Incorrect locally reconstructed clause')
            if i in present and r!=expected[i]:raise ValueError('Incorrect stored boundary clause')
            local.append(r)
        maximum=max(maximum,sum((v.bit_length()+7)//8 for r in local for v in r));done+=m
    if done!=n or expected[-1]!=(0,0): raise ValueError('Unreached final boundary')
    return full|dict(blocks=len(blocks),max_block_rows=max(m for _,m in blocks),
        stored_cross_block_clauses=nwords,cross_block_parent_references=cross,
        max_local_coordinate_payload_bytes=maximum,all_local_replays_checked=True)
if __name__=='__main__':
    p=ArgumentParser()
    for f in ['source','cnf','trace','checker','decoder']:p.add_argument(f,type=Path)
    a=p.parse_args();print(json.dumps(verify(a.source,a.cnf,a.trace,a.checker,a.decoder),indent=2))
