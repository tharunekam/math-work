"""Partition the exact preorder into kernel-checkable straight-line lemmas of bounded size."""
from dataclasses import dataclass
from pathlib import Path
import json, struct, hashlib, sys
p=Path(__file__).resolve().parent
folder=p/'chunks';folder.mkdir(exist_ok=True)
limit=int(sys.argv[1]) if len(sys.argv)>1 else 256
edges=[(a,d,17) for d in range(1,18) for a in range(278-16*d)]+[(261,1,15)]
orig=p.parent/'lookahead/hitting';raw=(orig/'eight-proof/hitting-certificate.bin').read_bytes()
words=[n for n, in struct.iter_unpack('<H',raw)]
seeds=[int(x)-1 for x in (orig/'comparison/eight/assumptions.txt').read_text().split()]
def red(rs,bs,x):
 for y in rs:
    a,b=sorted((x,y));d=b-a
    if d:
      if d<=a:bs|=1<<(a-d)
      bs|=1<<(b+d)
      if d%2==0:bs|=1<<(a+d//2)
 return (x,*rs),bs
@dataclass
class Node:
    state: tuple
    code: int
    children: list
    cost: int
@dataclass
class Cut:
    num: int
    cost: int=1
chunks=[]
def emit(node):
    children=[];seq=[]
    def flatten(n):
        if isinstance(n,Cut):
            seq.append(5000+len(children));children.append(n.num);return
        seq.append(n.code)
        for c in n.children:flatten(c)
    flatten(node)
    assert len(seq)==node.cost and len(seq)<=limit
    chunks.append((node.state,seq,children));return Cut(len(chunks)-1)
def parse(i,rs,bs):
 a,d,k=edges[words[i]-1];i+=1; cs=[];st=(rs,bs)
 for j in range(k):
    x=a+j*d
    if (bs>>x)&1:continue
    i,c=parse(i,*red(rs,bs,x));cs.append(c);bs|=1<<x
 cost=1+sum(c.cost for c in cs)
 while cost>limit:
    ix=max(range(len(cs)),key=lambda j:cs[j].cost);old=cs[ix]
    assert old.cost>1
    cs[ix]=emit(old);cost-=old.cost-1
 return i,Node(st,8191 if k==15 else a+278*(d-1),cs,cost)
rs=(278,);bs=(1<<276)|(1<<277)
for x in seeds:rs,bs=red(rs,bs,x)
end,node=parse(0,rs,bs);assert end==len(words)
root=emit(node).num
def pack(ns):
 blocks=[]
 for i in range(0,len(ns),64):
    v=1
    for x in reversed(ns[i:i+64]):v=8192*v+x
    blocks.append('0x'+format(v,'x'))
 return '['+','.join(blocks)+']'
def block(i,entry):
 (rs,bs),seq,ds=entry
 cuts='['+','.join(f's{j}' for j in ds)+']'
 expr='⟨['+','.join(map(str,rs))+'],0x'+format(bs,'x')+'⟩'
 hs=('⟨'+','.join([f'p{j} hn hp' for j in ds]+['trivial'])+'⟩') if ds else 'trivial'
 return f'''def s{i} : State := {expr}
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p{i} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : ¬(s{i}.OK f) :=
  refuteChunk s{i} {cuts} {pack(seq)} (by decide +kernel) hn hp {hs}
'''
body=[block(i,c) for i,c in enumerate(chunks)]
for i,s in enumerate(body):(folder/f'chunk-{i:04}.txt').write_text(s)
fin=f'''
def eightSeeds : List Nat := [{','.join(map(str,seeds))}]

theorem eight_excluded (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ eightSeeds, f x = true := by
  intro hh
  have allLt : ∀ x ∈ eightSeeds, x < 278 := by simp [eightSeeds]
  have h : ∀ x ∈ eightSeeds, extend f x = true := fun x hx => by
    simpa [extend,allLt x hx] using hh x hx
  have hn := noTriple_of_cnf hf
  have hs := assume_ok hn (initial_of_cnf hf) eightSeeds h
  have eqs : same (assumeRed eightSeeds) s{root} = true := by decide +kernel
  exact p{root} hn (edges_of_cnf hf) ((same_eq eqs) ▸ hs)
'''
(p/'eight-final.lean.txt').write_text(fin)
mon=(p.parent/'formal/KernelBridge.lean').read_text()+(p/'CutBase.lean').read_text().split('import Mathlib.Tactic',1)[1]+(p/'BridgeTail.lean.txt').read_text()+'\nnamespace GreenHitting\n'+''.join(body)+fin+'\nend GreenHitting\n'
(p/'ChunkedEight.lean').write_text(mon)
info={'source_bytes':len(mon.encode()),'chunk_limit':limit,'chunks':len(chunks),'max_local_nodes':max(len(s) for _,s,_ in chunks),'root':root,'certificate_words':len(words),'extra_cut_words':sum(len(ds) for _,_,ds in chunks),'distribution':[len(s) for _,s,_ in chunks],'source_sha256':hashlib.sha256(mon.encode()).hexdigest()}
(p/'partition.json').write_text(json.dumps(info,indent=2)+'\n');print({k:v for k,v in info.items() if k!='distribution'})
