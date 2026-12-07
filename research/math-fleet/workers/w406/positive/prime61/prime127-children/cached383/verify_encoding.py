"""Reopen every emitted price byte, cursor, state and dependency without the emitter."""
from pathlib import Path
import hashlib,json,re,sys
source,original,partition=map(Path,sys.argv[1:])
s=source.read_text()
plan=json.loads(partition.read_text()); gs=plan['groups']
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
old=packet(original.read_text());new=packet(s);bs=gs[-1]['before'];es=gs[-1]['after']
ranges=[]
for i,(lo,hi) in enumerate(((bs[0]//8,(es[0]+7)//8),(bs[1],es[1]))):
    before=bytes(byte(old[i],j) for j in range(lo,hi+1))
    after=bytes(byte(new[i],j) for j in range(lo,hi+1));assert before==after
    ranges.append([lo,hi,len(before),hashlib.sha256(before).hexdigest()])
fs=list(map(int,re.search(r'private def factors : Array ℕ := #\[([^\]]+)\]',s)[1].split(',')))
checks=re.findall(r'^(?:private )?def c(\d+) := check (0x[\da-f]+) \[([^\]]*)\]',s,re.M);assert len(checks)==len(gs)
for (idx,num,terms),g in zip(checks,gs,strict=True):
    num=int(num,16)
    def get():
        global num
        value=shift=0
        for _ in range(32):
            b=num%256;num//=256;value+=(b&127)<<shift
            if b<128:return value
            shift+=7
        raise ValueError('unterminated encoding')
    l,c,e,n=[get() for _ in range(4)];xs=[fs[get()] for _ in range(n)]
    prior,b,o,k,nn,db,do,dk,dn=[get() for _ in range(9)];assert num==0
    assert (l,c,str(1<<e),list(map(str,xs)),max(xs),prior)==(g['level'],0,g['D'],g['X'],g['b'],g['prior'])
    def pos(b,o,k,n):return [b,o,k,k+n-1 if n else -1]
    assert pos(b,o,k,nn)==g['before'] and pos(b+db,o+do,k+dk,dn)==g['after']
    deps=list(map(int,re.findall(r'(?:asCut|cut) c(\d+)',terms)));assert deps==g['deps'] and all(v<int(idx) for v in deps)
def from_root():
    seen=set();stack=[len(gs)-1]
    while stack:
        i=stack.pop();assert i not in seen;seen.add(i);stack.extend(gs[i]['deps'])
    return seen
assert from_root()==set(range(len(gs)))
print(json.dumps({'complete_checkpoints':len(checks),'packet_ranges':ranges,'root':gs[-1]},indent=2))
