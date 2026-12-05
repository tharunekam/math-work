"""Recreate the 23 canonical trie boundaries in Lean world order from the authenticated 8,779-row table."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import lzma
from pathlib import Path

p=ArgumentParser(description=__doc__)
p.add_argument("package",type=Path);p.add_argument("out",type=Path)
p.add_argument("--boards",type=int,nargs="*",default=[]);p.add_argument("--meta",type=Path)
a=p.parse_args();base=a.package.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
here=Path(__file__).resolve().parent
h=lambda x:sha256(x).hexdigest()
source=lzma.decompress(next((base/"sliced8779").glob("*.lean.xz")).read_bytes()).decode()
common="import Init\n"+source[:source.index("namespace W40FullCover")].split("\n",1)[1]
assert h(common.encode())=="8d7ac1976ace8df7b618c8929f7b904a59e162759b63b713ac16cbc436043eda"
(out/"Common.lean").write_text(common)
pages=[]
for line in common.splitlines():
    if line.startswith("private def rowPage"):
        label,contents=line.split(" : Array Nat := #[")
        assert int(label.removeprefix("private def rowPage"))==len(pages)
        pages.append([int(n,0) for n in contents.removesuffix("]").split(",")])
rows={}
for i in range(8779):
    packed=pages[i//256][i//8%32]>>(68*(i%8)) & ((1<<68)-1)
    j=packed%65536;tape=packed>>16;clause=[]
    while tape>1:
        clause.append(tape%4096);tape>>=12
    assert tape==1 and len(clause) in [1,2,3,4] and j not in rows
    rows[j]=clause
directions=json.loads(lzma.decompress((base/"schedules/directed.json.xz").read_bytes()))
raw=lzma.decompress((here/"canonical-columns.txt.xz").read_bytes())
seedmeta=json.loads((base/"trie/checked-initial-columns.json").read_bytes())
assert h(raw)==seedmeta["canonical_columns_sha256"]
board=list(map(lambda x:int(x,16),raw.decode().splitlines()))
width=17329;limit=(1<<width)-1
assert len(board)==2080 and len(directions)==22

def trie_source(values,n):
    name=f"WaveBoundary{n}";source=["import Common",f"namespace {name}","open W40MaskTrie"]
    def encode(table,depth,label):
        if not table:return "(.empty)"
        value=table.pop(0,0);left={};right={}
        for k,m in table.items():
            (right if (k-1)%2 else left)[(k-1)//2]=m
        left_ref=encode(left,depth+1,label+"l")
        right_ref=encode(right,depth+1,label+"r")
        expr=f"(.node {hex(value)} {left_ref} {right_ref})"
        if depth%3==0:
            source.append(f"def {label} : Trie := {expr}")
            return label
        return expr
    root=encode({i:x for i,x in enumerate(values) if x},0,"bits")
    source.extend([f"def board : W40PackedBoard.Board := ⟨17329,{root}⟩",f"end {name}"])
    return ("\n".join(source)+"\n").encode()

boundaries=[];visits=0
for n in range(23):
    conflict=0
    for j in range(0,len(board),2):conflict |= board[j]&board[j+1]
    data="\n".join(map(hex,board)).encode()
    item=dict(index=n,columns_sha256=h(data),columns=2080,conflicted_worlds=conflict.bit_count(),steps=visits)
    if n in a.boards:
        lean=trie_source(board,n)
        (out/f"WaveBoundary{n}.lean").write_bytes(lean)
        item["lean_sha256"]=h(lean)
    boundaries.append(item)
    if n==22:break
    for j,dirs in directions[n]:
        c=rows[j];opposite=[board[x^1] for x in c]
        for k,x in enumerate(c):
            if not dirs>>k&1:continue
            value=limit
            for t,neg in enumerate(opposite):
                if t!=k:value&=neg
            board[x]|=value
        visits+=1
assert boundaries[-1]["conflicted_worlds"]==17329 and visits==74055
if a.meta:a.meta.write_text(json.dumps(boundaries,indent=2)+'\n')
(out/"boundaries.json").write_text(json.dumps(boundaries,indent=2)+'\n')
