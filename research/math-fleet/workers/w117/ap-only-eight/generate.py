"""Independently replay W02's 256-point positive-AP certificate and generate ordinary Lean cut lemmas."""
from dataclasses import dataclass
from collections import Counter
import argparse
import functools
import hashlib
import json
from pathlib import Path
import struct

p=argparse.ArgumentParser()
p.add_argument("binary",type=Path)
p.add_argument("output",type=Path)
p.add_argument("--limit",type=int,default=192)
p.add_argument("--shards",type=int,default=16)
args=p.parse_args()
p=args.output
p.mkdir(exist_ok=True,parents=True)
raw=args.binary.read_bytes()
if hashlib.sha256(raw).hexdigest()!="64a3ff0141a4d6f70b41de8fb1c509c39d24e00bcd7079e9730ad57a4800ad8b":
    raise ValueError("Wrong original binary")
words=tuple(n for n, in struct.iter_unpack("<H",raw))
seeds=(241,228,209,145,170,183,184,149)
edges=[(a,d,tuple(a+j*d for j in range(17))) for d in range(1,16) for a in range(256-16*d)]
assert len(edges)==1920 and len(words)==201363
stats=Counter()
@functools.lru_cache(maxsize=None)
def completions(a,b):
    if a==b:return 0
    if a>b:a,b=b,a
    d=b-a
    return (1<<(b+d)) | ((1<<(a-d)) if d<=a else 0) | ((1<<(a+d//2)) if d%2==0 else 0)
def red(rs,bs,x):
    for y in rs: bs |= completions(x,y)
    return (x,)+rs,bs
@dataclass
class Node:
    state:tuple
    code:int
    kids:list
    cost:int
@dataclass
class Cut:
    idx:int
    cost:int=1
chunks=[]
def emit(n):
    deps=[]; code=[]
    def walk(t):
        if isinstance(t,Cut):
            code.append(5000+len(deps));deps.append(t.idx)
        else:
            code.append(t.code)
            for c in t.kids:walk(c)
    walk(n)
    assert len(code)==n.cost and len(code)<=args.limit
    chunks.append((n.state,tuple(code),tuple(deps)))
    return Cut(len(chunks)-1)
index=0
def visit(rs,bs,depth):
    global index
    assert not any((bs>>x)&1 for x in rs)
    word=words[index];index+=1
    assert 1<=word<=len(edges)
    a,d,e=edges[word-1]
    assert not any(x in rs for x in e)
    stats["depth"]=max(stats["depth"],depth)
    state=rs,bs;kids=[]
    for x in e:
        if (bs>>x)&1:continue
        kids.append(visit(*red(rs,bs,x),depth+1))
        bs |= 1<<x
    stats["conflict" if not kids else "forced" if len(kids)==1 else "branch"]+=1
    cost=1+sum(k.cost for k in kids)
    while cost>args.limit:
        j=max(range(len(kids)),key=lambda k:kids[k].cost)
        old=kids[j]
        assert old.cost>1
        kids[j]=emit(old)
        cost-=old.cost-1
    return Node(state,a+256*(d-1),kids,cost)
rs=();bs=0
for x in seeds:rs,bs=red(rs,bs,x)
root=emit(visit(rs,bs,0)).idx
assert index==len(words) and dict(stats)=={"depth":21,"branch":45033,"forced":102933,"conflict":53397}
def ns(xs):return "["+",".join(map(str,xs))+"]"
def packed(code):
    result=[]
    for i in range(0,len(code),64):
        v=1
        for w in reversed(code[i:i+64]):v=8192*v+w
        result.append(hex(v))
    return ns(result)
opt="set_option maxHeartbeats 160000000\nset_option maxRecDepth 200000\n"
states=["import APCore\nnamespace GreenAP256\n"]
shards=[["import APStates\nnamespace GreenAP256\n"+opt] for _ in range(args.shards)]
basenames=[f"APShard{i:02}" for i in range(args.shards)]
join=["\n".join("import "+name for name in basenames)+"\nnamespace GreenAP256\n"+opt]
load=[0]*args.shards
assigned=[None]*len(chunks)
for i in sorted(range(len(chunks)),key=lambda i:-len(chunks[i][1])):
    k=min(range(args.shards),key=load.__getitem__)
    assigned[i]=k;load[k]+=len(chunks[i][1])
for i,((rs,bs),code,deps) in enumerate(chunks):
    states.append(f"def s{i} : State := ⟨{ns(rs)},{hex(bs)}⟩\n")
    cuts=ns([f"s{j}" for j in deps])
    shards[assigned[i]].append(f"theorem step{i} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : AllBad f {cuts} → ¬(s{i}.OK f) :=\n  refuteChunk s{i} {cuts} {packed(code)} (by decide +kernel) hn hp\n")
    hs="⟨"+",".join([f"p{j} hn hp" for j in deps]+["trivial"])+"⟩" if deps else "trivial"
    join.append(f"theorem p{i} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : ¬(s{i}.OK f) := step{i} hn hp {hs}\n")
def write(name,lines):
    (p/name).write_text("".join(lines)+"end GreenAP256\n")
write("APStates.lean",states)
for i,lines in enumerate(shards):
    write(basenames[i]+".lean",lines)
    with (p/(basenames[i]+".lean")).open("a") as out:
        chosen=next(j for j,k in enumerate(assigned) if k==i)
        out.write(f"#print axioms GreenAP256.step{chosen}\n")
join+=["def seed : List Nat := "+ns(seeds)+"\n",f"""theorem templateEight {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) :
    ¬ ∀ x ∈ seed, f x = true := by
  intro h
  have hs := assume_ok hn (initial_ok f) seed h
  have eqs : same (assumeRed seed) s{root} = true := by decide +kernel
  exact p{root} hn hp ((same_eq eqs) ▸ hs)
"""]
write("APJoined.lean",join)
with (p/"APJoined.lean").open("a") as f: f.write("#print axioms GreenAP256.templateEight\n")
info={"binary_sha256":hashlib.sha256(raw).hexdigest(),"binary_bytes":len(raw),"consumed_words":index,"positive_AP17_edges":len(edges),"zero_based_normalized_seed":list(seeds),"initial_ambient_state":{"red":[],"blue":0},"nodes":stats,"chunk_count":len(chunks),"root_cut":root,"cut_limit":args.limit,"shard_count":args.shards,"words_per_shard":load,"true_AP_words":sum(len(t[1])-len(t[2]) for t in chunks),"boundary_references":sum(len(t[2]) for t in chunks),"sha256":{s.name:hashlib.sha256(s.read_bytes()).hexdigest() for s in sorted(p.glob("AP*.lean")) if s.name!="APCore.lean"}}
assert info["true_AP_words"]==index
(p/"partition.json").write_text(json.dumps(info,indent=2)+"\n")
print(json.dumps({k:v for k,v in info.items() if k!="sha256"}))
