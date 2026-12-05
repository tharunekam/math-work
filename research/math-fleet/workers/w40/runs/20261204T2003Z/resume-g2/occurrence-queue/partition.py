"""Generate prefix case splits that bound the kernel cost of each actual refutation."""
from pathlib import Path
import json,sys,subprocess,time,hashlib
from dataclasses import dataclass
tree,assum,wd,idx,limit,L,out=sys.argv[1:];i=int(idx);cap=int(limit);wd=Path(wd).resolve();L=Path(L);out=Path(out);out.mkdir(exist_ok=True,parents=True)
here=Path(__file__).resolve().parent;check=here.parent/'reflection-candidate/check.py'
@dataclass
class Node:
 v:int
 a:object=None
 b:object=None
 size:int=0
tok=iter(map(int,Path(tree).read_text().splitlines()[i].split()[4:]))
def read():
 x=next(tok)
 if not x:return Node(0)
 a,b=read(),read();return Node(x,a,b,1+a.size+b.size)
r=read();assert next(tok,None) is None
state=sum(1<<(2*(abs(v)-1)+int(v<0)) for v in set(map(int,Path(assum).read_text().splitlines()[i].split()[2:])))
def atom(v):return 2*(abs(v)-1)+int(v>0)
def expr(n):return '.leaf' if n.v==0 else f'(.node {atom(n.v)} {expr(n.a)} {expr(n.b)})'
chunks=[]
def split(n,s):
 if n.size<=cap:
    j=len(chunks);chunks.append((s,n))
    return f'(fun g => W40FastDenseTree.impossible rows hm _ g _ frag{j})'
 k=atom(n.v);a=split(n.a,s|1<<(k^1));b=split(n.b,s|1<<k);return f'(cut {k} {a} {b})'
root=split(r,state)
def run(name,txt,scope):
 from os import environ
 p=wd/(name+'.lean');ref=out/(name+'.json');p.write_text(txt)
 if ref.exists() and (wd/(name+'.olean')).exists() and json.loads(ref.read_text())['exit']==0:return
 cmd=[sys.executable,str(check),str(L),str(p),str(wd),str(ref),'--scope',scope]
 subprocess.run(cmd,check=True)
names=[]
for j,(s,n) in enumerate(chunks):
 name=f'Q{i}Part{j}';names.append(name)
 txt=f'import FastDenseTree\nimport Pre{i}\nnamespace W40Bench{i}\nset_option maxRecDepth 16384 in\nset_option maxHeartbeats 50000000 in\ntheorem frag{j} : W40FastDenseTree.solve rows {hex(s)} {expr(n)} = true := by decide +kernel\nend W40Bench{i}\n'
 run(name,txt,f'Actual pair {i} partition {j+1}/{len(chunks)} with {n.size} internal splits and all original 1436 literal masks. Cached-mask numeric stage.')
name=f'Q{i}Complete'
cut='''private theorem cut {v : Nat → Bool} {s : Nat} (i : Nat)
    (a : W40MaskSolver.Good v (s ||| 2^(W40MaskSolver.flip i)) → False)
    (b : W40MaskSolver.Good v (s ||| 2^i) → False) (g : W40MaskSolver.Good v s) : False := by
  by_cases hi : W40MaskSolver.truth v i
  · exact a (W40MaskSolver.insert g (fun h => (W40MaskSolver.opposite v i).mp h hi))
  · exact b (W40MaskSolver.insert g hi)
'''
txt=''.join(f'import {n}\n' for n in names)+f'namespace W40Bench{i}\n'+cut+f'theorem refuted {{v : Nat → Bool}} (hm : ∀ r ∈ rows,W40MaskSolver.Models v r) (g : W40MaskSolver.Good v initial) : False :=\n  {root} g\nend W40Bench{i}\n#print axioms W40Bench{i}.refuted\n'
run(name,txt,f'All {len(chunks)} independently checked fragments of actual pair {i}, joined into the exact cached-row CNF semantic refutation.')
print(len(chunks),r.size,flush=True)
