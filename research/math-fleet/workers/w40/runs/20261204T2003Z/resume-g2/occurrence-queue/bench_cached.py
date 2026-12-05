"""Separate occurrence traversal cost from geometric row construction using actual hard-case input masks."""
from pathlib import Path
import sys
cnf,pairs,trees,choices,idx,wd=sys.argv[1:];i=int(idx);wd=Path(wd);rows=[]
for l in Path(cnf).read_text().splitlines():
 if l.startswith(('p','c')) or not l.strip():continue
 lits=[int(v) for v in l.split()][:-1];rows.append(sum(1<<(2*(abs(v)-1)+int(v>0)) for v in lits))
indices=list(map(int,Path(choices).read_text().splitlines()[i].split()));masks=[rows[j] for j in indices]
vs=list(map(int,Path(pairs).read_text().splitlines()[i].split()[2:]));state=sum(1<<(2*(abs(v)-1)+int(v<0)) for v in set(vs))
line=Path(trees).read_text().splitlines()[i].split();itr=iter(map(int,line[4:]));splits=0
def read():
 global splits
 x=next(itr)
 if not x:return '.leaf'
 splits+=1
 return f'(.node {2*(abs(x)-1)+int(x>0)} {read()} {read()})'
t=read();assert next(itr,None) is None
def seq(xs):return '['+','.join(map(hex,xs))+']'
src=f'import DenseTree\nnamespace W40Bench{i}\n'
for n,k in enumerate(range(0,len(masks),32)):src+=f'def m{n} : List Nat := '+seq(masks[k:k+32])+'\n'
src+='def rows := '+ ' ++ '.join(f'm{k}' for k in range((len(masks)+31)//32))+'\n'
src+=f'def tree : W40MaskSolver.Plan := {t}\ndef initial : Nat := {hex(state)}\nend W40Bench{i}\n'
(wd/f'Pre{i}.lean').write_text(src)
s=f'import Pre{i}\nnamespace W40Bench{i}\nset_option maxRecDepth 16384 in\nset_option maxHeartbeats 50000000 in\ntheorem checked : W40DenseTree.solve rows initial tree = true := by decide +kernel\n#print axioms checked\nend W40Bench{i}\n'
(wd/f'Cached{i}.lean').write_text(s);print(i,len(indices),splits,len(src))
