"""Check phase graphs with arbitrary extra white ticks, including mixed bursts."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re

p=argparse.ArgumentParser()
p.add_argument('--words',nargs='+',default=['1011'])
p.add_argument('--width',type=int,default=6)
p.add_argument('--gap',type=int,default=9)
p.add_argument('--tables',action='store_true')
p.add_argument('--verify-lean',type=Path)
args=p.parse_args()
assert args.width>0 and args.gap>0 and all(re.fullmatch('1[01]*',w) and w.endswith('1') for w in args.words)
M=1<<args.width
bits=[]; moves=[]; starts=[]; ends=[]
for word in args.words:
    starts.append(len(bits))
    for x in word+'0'*args.gap:
        moves.append([len(bits)+1]); bits.append(int(x))
    ends.append(len(bits)-1)
for e in ends:
    moves[e]=[e,*starts]
N=len(bits)*M
edges=[]
for u in range(N):
    q,x=divmod(u,M)
    opts=[((((x<<1)|bits[q])^(x|((x>>1)|(b<<(args.width-1)))))%M) for b in [0,1]]
    edges.append([j*M+y for j in moves[q] for y in opts])
indices=[-1]*N;low=[-1]*N;active=[False]*N
id_of=[-1]*N;components=[];stack=[];index=0
for root in range(N):
    if indices[root]!=-1:
        continue
    indices[root]=low[root]=index;index+=1;active[root]=True;stack.append(root)
    dfs=[[root,0]]
    while dfs:
        v,j=dfs[-1]
        if j < len(edges[v]):
            w=edges[v][j]
            dfs[-1][1]+=1
            if indices[w]==-1:
                indices[w]=low[w]=index;index+=1;active[w]=True;stack.append(w);dfs.append([w,0])
            elif active[w]:
                low[v]=min(low[v],indices[w])
        else:
            if low[v]==indices[v]:
                z=[]
                while True:
                    w=stack.pop();active[w]=False;id_of[w]=len(components);z.append(w)
                    if w==v:break
                components.append(z)
            dfs.pop()
            if dfs:
                a=dfs[-1][0];low[a]=min(low[a],low[v])
rank=[0]*len(components);record={}
for i,z in enumerate(components):
    out={id_of[w] for v in z for w in edges[v] if id_of[w]!=i}
    assert all(j<i for j in out)
    rank[i]=max((rank[j]+1 for j in out),default=0)
    if len(z)>1 or z[0] in edges[z[0]]:
        states=defaultdict(set)
        for v in z:
            phase,x=divmod(v,M)
            states[phase].add(bits[phase]|(x&1))
        assert all(len(h)==1 for h in states.values()), (args.words,args.gap,i)
        record[i]=sum(next(iter(h))<<q for q,h in states.items())
patterns=sorted(set(record.values()),key=lambda v:hex(v)[2:])
ranks=[rank[i] for i in id_of]
classes=[patterns.index(record[i]) if i in record else len(patterns) for i in id_of]
for v,targets in enumerate(edges):
    phase,x=divmod(v,M)
    for w in targets:
        if ranks[w]>=ranks[v]:
            assert ranks[w]==ranks[v] and classes[w]==classes[v] and classes[v]<len(patterns)
            assert bits[phase]|(x&1) == (patterns[classes[v]]>>phase)&1
def packed(values):
    b=max(values).bit_length()
    return b,hex(sum(v<<(b*i) for i,v in enumerate(values)))[2:]
rb,rt=packed(ranks);cb,ct=packed(classes)
r=dict(words=args.words,minimum_white_gap=args.gap,width=args.width,phases=len(bits),states=N,
    choices=sum(map(len,edges)),distinct_edges=sum(len(set(z)) for z in edges),components=len(components),
    recurrent=[dict(vertices=len(components[i]),effective_gate_word=hex(w)) for i,w in record.items()],
    patterns=[hex(w) for w in patterns],maximum_rank=max(rank),rank_bits=rb,class_bits=cb)
if args.verify_lean:
    s=args.verify_lean.read_text()
    assert int(re.search(r'private def ranks : Nat := (0x[0-9a-f]+)',s)[1],16)==int(rt,16)
    assert int(re.search(r'private def classes : Nat := (0x[0-9a-f]+)',s)[1],16)==int(ct,16)
    r['verified_source_sha256']=sha256(args.verify_lean.read_bytes()).hexdigest()
if args.tables:r.update(rank_hex=rt,class_hex=ct)
print(json.dumps(r,indent=2))
