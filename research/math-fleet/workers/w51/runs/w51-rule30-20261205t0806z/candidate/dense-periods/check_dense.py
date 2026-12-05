"""Construct and independently replay the dense Rule 30 clock certificate."""
import argparse
import json
import re
import sys
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('--width',type=int,default=6)
parser.add_argument('--allow-gap-five',action='store_true')
parser.add_argument('--allow-six-black',action='store_true')
parser.add_argument('--tables',action='store_true')
parser.add_argument('--verify',type=Path)
args=parser.parse_args()
M=1<<args.width
bits=[1]*7+[0]*6+[1,0]
routes=[[(i+1)%15] for i in range(15)]
routes[6]=[6,7]
routes[10]=[11,13]
routes[12]=[12,13]
if args.allow_gap_five: routes[10].append(12)
if args.allow_six_black: routes[5].append(7)
n=len(bits)*M
adj=[[] for _ in range(n)]
rev=[[] for _ in range(n)]
for i,move in enumerate(routes):
    for x in range(M):
        for j in move:
            for z in (0,1):
                y=(((x<<1)|bits[i])^(x|((x>>1)|(z*(M//2)))))%(M)
                a,b=i*M+x,j*M+y
                adj[a].append(b);rev[b].append(a)
sys.setrecursionlimit(5*n+100)
order=[]; seen=set()
def visit(a):
    if a in seen: return
    seen.add(a)
    for b in adj[a]: visit(b)
    order.append(a)
for a in range(n): visit(a)
ids=[None]*n;components=[]
def assign(a,c):
    if ids[a] is not None:return
    ids[a]=c;components[c].append(a)
    for b in rev[a]:assign(b,c)
for a in reversed(order):
    if ids[a] is None:
        components.append([]); assign(a,len(components)-1)
rank=[0]*len(components);word={};ambiguous=[]
for c in reversed(range(len(components))):
    members=components[c]
    successors={ids[b] for a in members for b in adj[a]}-{c}
    assert all(d>c for d in successors)
    rank[c]=max((rank[d]+1 for d in successors),default=0)
    if len(members)>1 or members[0] in adj[members[0]]:
        phases={}
        for a in members:
            i,x=divmod(a,M)
            phases.setdefault(i,set()).add(bits[i]|(x&1))
        if any(len(v)>1 for v in phases.values()):
            ambiguous.append(c)
        else:
            word[c]=sum(next(iter(v))<<i for i,v in phases.items())
report={'width':args.width,'phases':15,'states':n,'choices':sum(map(len,adj)),
    'distinct_edges':sum(len(set(a)) for a in adj),'components':len(components),
    'recurrent':[{'vertices':len(components[c]),'gate_mask':hex(w)} for c,w in sorted(word.items())],
    'ambiguous_components':[len(components[c]) for c in ambiguous],'max_rank':max(rank),
    'allow_gap_five':args.allow_gap_five,'allow_six_black':args.allow_six_black}
if not ambiguous:
    patterns=sorted(set(word.values()))
    ranks=[rank[c] for c in ids]
    kinds=[patterns.index(word[c]) if c in word else len(patterns) for c in ids]
    def pack(values):
        width=max(values).bit_length()
        return width,hex(sum(v<<(width*k) for k,v in enumerate(values)))
    rb,rtable=pack(ranks);kb,ktable=pack(kinds)
    for a,children in enumerate(adj):
        i,x=divmod(a,M)
        for b in children:
            assert ranks[b]<ranks[a] or (ranks[b]==ranks[a] and kinds[b]==kinds[a] and
                kinds[a]<len(patterns) and (bits[i]|(x&1))==(patterns[kinds[a]]>>i)&1)
    if args.tables:
        report.update(rank_bits=rb,rank_table=rtable,class_bits=kb,class_table=ktable,patterns=patterns)
    if args.verify:
        txt=args.verify.read_text()
        assert re.search(r'private def ranks : Nat := (0x[0-9a-f]+)',txt)[1]==rtable
        assert re.search(r'private def classes : Nat := (0x[0-9a-f]+)',txt)[1]==ktable
        assert f'if k=0 then {hex(patterns[0])} else {hex(patterns[1])}' in txt
print(json.dumps(report,indent=2))
