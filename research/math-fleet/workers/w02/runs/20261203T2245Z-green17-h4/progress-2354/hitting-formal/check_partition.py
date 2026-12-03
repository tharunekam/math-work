"""Replay all serialized chunks and their terminal state references without Lean."""
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent
info=json.loads((p/'partition.json').read_text())
states=[];cert=[];links=[]
for i in range(info['chunks']):
    t=(p/'chunks'/f'chunk-{i:04}.txt').read_text()
    m=re.search(r'State := ⟨\[([0-9,]+)\],(0x[0-9a-f]+)⟩',t)
    states.append((tuple(map(int,m.group(1).split(','))),int(m.group(2),16)))
    m=re.search(r'refuteChunk s\d+ \[([^\]]*)\] \[([^\]]+)\]',t)
    links.append([int(z[1:]) for z in m.group(1).split(',') if z])
    assert all(k<i for k in links[-1])
    words=[]
    for x in map(lambda s:int(s,16),m.group(2).split(',')):
        while x!=1:
            assert x>=8192
            words.append(x%8192);x//=8192
    cert.append(words)
def step(s,x):
    rs,bs=s
    for y in rs:
        if x==y:continue
        for z in [2*x-y,2*y-x]:
            if z>=0:bs|=1<<z
        if (x+y)%2==0:bs|=1<<((x+y)//2)
    return (x,*rs),bs
for k,cs in enumerate(cert):
    off=0
    def check(s):
        global off
        w=cs[off];off+=1
        if 5000<=w<8191:
            assert s==states[links[k][w-5000]]
            return
        a,d,n=(261,1,15) if w==8191 else (w%278,w//278+1,17)
        assert a+(n-1)*d<278
        rs,bs=s
        for j in range(n):
            x=a+j*d
            if(bs>>x)&1:continue
            check(step((rs,bs),x));bs |= 1<<x
    check(states[k]);assert off==len(cs)
out={'nodes':sum(len(s) for s in cert),'inter_chunk_checks':sum(len(x) for x in links),'original_nodes':info['certificate_words'],'all_serialized_cut_states_match':True,'chunks':len(cert)}
(p/'partition-data-audit.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
