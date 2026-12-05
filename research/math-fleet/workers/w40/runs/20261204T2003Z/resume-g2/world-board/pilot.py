"""Emit one proof computation shared by several independently bound actual reflected cases."""
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['trees','cores','out']:p.add_argument(k,type=Path)
p.add_argument('cases',type=int,nargs='+');p.add_argument('--rounds',type=int,default=14)
a=p.parse_args()
trees=a.trees.read_text().splitlines();cores=a.cores.read_text().splitlines();ids=set()
def plan(it):
    x=next(it)
    if x==0:return '(.leaf)'
    l,r=plan(it),plan(it)
    if x<0:l,r=r,l
    return f'(.split {abs(x)-1} {l} {r})'
s='''import SharedGeometry
namespace W40ActualShared
open W40SharedGeometry W40SharedWorlds W40Coloring W40Rules W40Reflection W40PairData W40FullPairs
'''
for i in a.cases:
    ids.update(map(int,cores[i].split()));s+=f'def tree{i} : W40PackedBoard.Tree := '+plan(iter(map(int,trees[i].split()[4:])))+'\n'
    s+=f'abbrev p{i} := cube (left (record {i}))\nabbrev q{i} := cube (right (record {i}))\ndef r{i} := region p{i} q{i} tree{i}\n'
s+='def rs := ['+','.join('r'+str(i) for i in a.cases)+']\n'
s+='def ids : List Nat := ['+','.join(map(str,sorted(ids)))+']\n'
s+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed : PLift (W40SharedWorlds.check rs (ids.map rule) 1040 {a.rounds} = true) := ⟨by decide +kernel⟩
'''
for j,i in enumerate(a.cases):
    proof='(List.mem_cons_self ..)'
    for _ in range(j):proof=f'(List.mem_cons_of_mem _ {proof})'
    s+=f'theorem target{i} {{h : Coloring}} (a : Holds h p{i}) (b : Holds (mirror h) q{i}) : Target h := W40SharedGeometry.target (t := tree{i}) rs ids 1040 {a.rounds} {proof} closed.down a b\n'
s+='end W40ActualShared\n'+''.join(f'#print axioms W40ActualShared.target{i}\n' for i in a.cases)
a.out.write_text(s)
