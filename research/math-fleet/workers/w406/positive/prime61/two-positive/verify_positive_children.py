"""Read source-independent byte ranges and the exact closed checkpoint graph of each positive child."""
from pathlib import Path
import json,re,hashlib,sys
work=Path(sys.argv[1]);base=work/'opposite'
source=(work/'lifted-H1.lean').read_text()
def packet(source):
    pair=source.split('def packet : Packet :=',1)[1].split('⟩',1)[0]
    tokens=iter(re.findall(r'\((?:\.branch|\.word|B|W)|0x[\da-f]+|(?<=[W ])0(?=\))|\)',pair))
    def parse():
        t=next(tokens)
        if 'branch' in t or t=='(B': result=(parse(),parse())
        else: result=int(next(tokens),0)
        assert next(tokens)==')'
        return result
    return parse(),parse()
def byte(node,idx):
    n=idx//512
    while isinstance(node,tuple):
        node=node[n%2];n//=2
    return 0 if n else (node>>(8*(idx%512)))%256

old=packet(source)
report=[]
def checkpoints(s):
    return {int(m[1]):m[0] for m in re.finditer(r'^private def a(\d+) := [CM] 0x[\da-f]+ .*$',s,re.M)}
allrows=checkpoints(source)
plan=json.loads((work/'closed-local-rows.json').read_text())['branches'][0]['retained_hypotheses']
for n,row in enumerate(plan[:2],1):
    s=(base/f"Positive{row['state']['b']}.lean").read_text()
    cur=checkpoints(s); assert all(allrows[i]==v for i,v in cur.items())
    root=int(re.search(r' := \(P a(\d+)\)\.proof',s)[1])
    used=set();stack=[root]; edges=0
    while stack:
        i=stack.pop()
        assert i not in used
        used.add(i)
        for k in re.findall(r'\b[ZP] a(\d+)',cur[i]):
            k=int(k);assert k<i;stack.append(k);edges+=1
    assert used==set(cur) and edges+1==len(cur)
    ranges=[];new=packet(s)
    start,stop=row['before'],row['after']
    for i,(lo,hi) in enumerate(((start[0]//8,(stop[0]+7)//8),(start[1],stop[1]))):
        b=bytes(byte(old[i],j) for j in range(lo,hi+1))
        a=bytes(byte(new[i],j) for j in range(lo,hi+1))
        assert a==b
        ranges.append(dict(start=lo,end=hi,bytes=len(b),sha256=hashlib.sha256(b).hexdigest()))
    assert s.splitlines()[0].endswith('_H1_R1') and f'_H1_R1.H{n} := by' in s
    report.append(dict(child=n,states=row['subtree_states'],root=root,original_chunk_hashes=len(cur),edges=edges,packet_ranges=ranges,whole_source_sha256=hashlib.sha256(s.encode()).hexdigest()))
print(json.dumps(report,indent=2))
