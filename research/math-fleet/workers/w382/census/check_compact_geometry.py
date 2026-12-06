"""Replay physical branch diagrams directly on 90-bit progression-free selections."""
import hashlib
import json
import sys
from pathlib import Path
from collections import Counter
def replay(directory):
    rows=[]
    for population in (23,24):
        rows += [(int(line.split()[0]),40-population) for line in
                 (directory/f'dense{population}.tsv').read_text().splitlines()]
    table=directory/'compact-dense.tsv'
    encoded=table.read_bytes()
    programs=encoded.decode('ascii').splitlines()
    assert len(rows)==len(programs)==2894
    assert len({w for w,k in rows})==2894
    capacities={1:1,4:3,5:4,7:5,12:8,14:9,16:10,18:11,20:12,22:13,23:14}
    steps=range(1,30)
    def legal(board):
        return not any(board & (board>>d) & (board>>(2*d)) & (board>>(3*d)) for d in steps)
    def interval_cost(seats):
        suffix=[46]*45+[0]
        for i in range(44,-1,-1):
            for n,upper in capacities.items():
                if i+n<=45:
                    cost=min(upper,((seats>>i)&((1<<n)-1)).bit_count())+suffix[i+n]
                    if cost<suffix[i]:suffix[i]=cost
        return suffix[0]
    total=leaves=depth=0;largest=(0,0);hist=Counter();exact24=[]
    for (word,bound),line in zip(rows,programs,strict=True):
        w,k,program=line.split('\t')
        assert (int(w),int(k))==(word,bound) and word.bit_count()+bound==40 and legal(word)
        i=0
        def visit(chosen,off,level):
            nonlocal i,leaves,depth
            assert i<len(program)
            value=ord(program[i])-ord('0');i+=1
            assert 0<=value<=45 and not(chosen&off)
            occupied=word|(chosen<<45)
            assert legal(occupied)
            depth=max(depth,level)
            if value:
                bit=1<<(value-1)
                assert not((chosen|off)&bit) and legal(occupied|(bit<<45))
                visit(chosen,off|bit,level+1)
                visit(chosen|bit,off,level+1)
            else:
                possible=chosen
                for point in range(45):
                    bit=1<<point
                    if not((chosen|off)&bit) and legal(occupied|(bit<<45)):possible|=bit
                assert interval_cost(possible)<=bound,(word,chosen,off)
                leaves+=1
        visit(0,0,0)
        assert i==len(program) and i%2==1
        total+=i;hist[i]+=1
        if i>largest[0]:largest=(i,word)
        if bound==16:exact24.append({'mask':word,'nodes':i})
    return dict(profiles=len(rows),nodes=total,leaves=leaves,maximum_depth=depth,
                largest_nodes=largest[0],largest_left=largest[1],single_leaf=hist[1],
                cases_24=exact24,certificate_sha256=hashlib.sha256(encoded).hexdigest(),
                certificate_bytes=len(encoded),raw_input_files={s:hashlib.sha256((directory/s).read_bytes()).hexdigest() for s in ('dense23.tsv','dense24.tsv')},
                interval_capacities=capacities)
if __name__=='__main__': print(json.dumps(replay(Path(sys.argv[1]).resolve()),indent=2))
