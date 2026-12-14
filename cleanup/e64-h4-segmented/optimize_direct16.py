from pathlib import Path
from hashlib import sha256
import re,sys
p=Path(sys.argv[1]); raw=p.read_bytes()
assert sha256(raw).hexdigest()=='30718039714478046afc900d5d34630ff8a4003b1bfc4bbdca65874fd565df3c'
s=raw.decode(); ns='namespace W402.LongestPath.Fixed.BlockPlanData'
def pages(name):
    return [int(x,16) for x in re.findall(r'0x[0-9a-f]+',s.split('private def '+name+' (',1)[1].split(':=',1)[1].split('\n\n',1)[0])]
hints={}
for i,v in enumerate(pages('fanPage16')):
    for _ in range(22):
        k=v%512;c=(v>>9)%32;w=(v>>14)%16;v>>=18
        if not c:break
        assert i*512+k not in hints
        hints[i*512+k]=[(v>>(j*w))%2**w for j in range(c)];v>>=c*w
    assert not v
assert len(hints)==697 and sum(map(len,hints.values()))==875
def hint(ks):
    if len(ks)==1:
        k=ks[0];return f'(if offset = {k} then ['+', '.join(f'(0, {v})' for v in hints[k])+'] else [])'
    j=len(ks)//2;return f'(if offset < {ks[j]} then {hint(ks[:j])} else {hint(ks[j:])})'
a=s.index('private def fanPage16');b=s.index('\nend W402.LongestPath.Fixed.BlockPlanData',a);a=s.rfind(ns+'\n\nprivate def fanPairs',0,a)
s=s[:a]+ns+'\nprivate def hint16 (offset : Nat) : List (Nat × Nat) :=\n  '+hint(sorted(hints))+s[b:]
assert sha256(s.encode()).hexdigest()=='1fb5f69ee5927f1a1d5a438b7d1b512cf637ec4ab806708e2acf5409cfad3807'
D={k:pages(k+'16') for k in ['boardPage','recordPage','boardIndex','recordIndex']}
def f(k,o,w):
    i,r=divmod(o,2048);v=D[k][i]>>r
    if r+w>2048:v|=D[k][i+1]<<(2048-r)
    return v%2**w
bs=[];ts=[];base=sum(1<<(22*i+j) for i in range(16) for j in range(16) if abs(i-j)==1)
for i in range(210):
    o=f('boardIndex',14*i,14);n=f('boardPage',o,5);m=f('boardPage',o+5,2);o+=7
    marks=0
    for j in range(m):marks|=1<<f('boardPage',o+5*j,5)
    o+=5*m;cnt=f('boardPage',o,4);o+=4;e=base
    for j in range(cnt):
        c=f('boardPage',o+8*j,8);v=next(v for v in range(22) if c<(v+1)*v//2);u=c-v*(v-1)//2
        assert 0<=u<v<n;e|=1<<(22*u+v)|1<<(22*v+u)
    bs.append(f'⟨{n}, {hex(e)}, {hex(marks)}⟩')
def pairs(xs):return '['+', '.join(f'({a}, {b})' for a,b in xs)+']'
for i in range(29):
    o=f('recordIndex',14*i,14);g=lambda j,w:f('recordPage',o+j,w);a=g(1,8);b=g(9,16);k=25
    if g(0,1):
        n=g(k,9);k+=9;ins=[(g(k+16*j,8),g(k+16*j+8,8)) for j in range(n)];k+=16*n
        n=g(k,9);k+=9;outs=[(g(k+16*j,8),g(k+16*j+8,8)) for j in range(n)]
        ts.append(f'Task.block {a} {b} {pairs(ins)} {pairs(outs)}')
    else:
        n=g(k,5);k+=5;ts.append(f'Task.combine {a} {b} '+str([g(k+8*j,8) for j in range(n)]))
def choose(xs,lo=0):
    if len(xs)==1:return xs[0]
    j=len(xs)//2;return f'(if i < {lo+j} then {choose(xs[:j],lo)} else {choose(xs[j:],lo+j)})'
a=s.index(ns+'\nstructure Data where');b=s.index('private def Data.tasks',a)
s=s[:a]+'''namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open W402.SlotMemo
open SimpleGraph

deriving instance DecidableEq for PackedBoard

inductive Task where
  | block (root offset : Nat) (inputs outputs : List (Nat × Nat))
  | combine (root offset : Nat) (children : List Nat)

structure Data where
  recordCount : Nat
  rootId : Nat
  board : Nat → Nat → PackedBoard
  task : Nat → Task

private def board16 (i : Nat) : PackedBoard :=
  if i < 210 then '''+choose(bs)+''' else ⟨0, 0, 0⟩

private def task16 (i : Nat) : Task :=
  if i < 29 then '''+choose(ts)+''' else Task.combine 0 0 []

def p16 : Data := ⟨29, 209, fun _ i => board16 i, task16⟩

'''+s[b:]
raw=s.encode();assert len(raw)==291127 and sha256(raw).hexdigest()=='28f023ff67e48ca9aa1d402ddc11c872bbd355b530e975cabc30997ad23084e8'
p.write_bytes(raw);print(p,len(raw),sha256(raw).hexdigest())
