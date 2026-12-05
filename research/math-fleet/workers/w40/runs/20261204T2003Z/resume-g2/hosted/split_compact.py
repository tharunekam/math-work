"""Materialize a true Boolean partition of a compact case into smaller checked boards."""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'pruned'))
from numerals import pack


@dataclass
class Tree:
    literal: int
    yes: object
    no: object
    rows: int

    def tokens(self):
        yield self.literal
        if self.literal:
            yield from self.yes.tokens()
            yield from self.no.tokens()


def decode(raw):
    tokens=iter(map(int,raw.split()))
    def read():
        v=next(tokens)
        if not v:return Tree(0,None,None,1)
        left,right=read(),read()
        if v<0:left,right=right,left
        return Tree(abs(v),left,right,left.rows+right.rows)
    t=read()
    if next(tokens,None) is not None:raise ValueError('Trailing certificate tokens')
    return t


def cube_text(cube):
    return '['+','.join(f'({abs(x)-1},{str(x>0).lower()})' for x in cube)+']'


def leaf_case(parent,raw_rows,tree,path,name,folder):
    folder.mkdir(parents=True,exist_ok=True)
    prefix=path+parent['prefix_units']
    original=raw_rows[:len(raw_rows)-len(parent['prefix_units'])]
    rows=original+[f'{x} 0' for x in prefix]
    cnf=folder/'core.cnf';cnf.write_text(f'p cnf 1040 {len(rows)}\n'+'\n'.join(rows)+'\n')
    ts=list(tree.tokens());raw=(' '.join(map(str,ts))+'\n').encode()
    (folder/'stage6.tree').write_bytes(raw)
    _,_,fuel=pack(ts,11)
    meta={'node':name,'parent':parent['node'],'group':parent['group'],'canonical_case':parent['canonical_case'],
          'parent_tree_sha256':parent['tree_sha256'],'prefix_units':prefix,'fuel':fuel,
          'shared_core_sha256':sha256(cnf.read_bytes()).hexdigest(),'tree_sha256':sha256(raw).hexdigest()}
    out=folder/'subcase.json';out.write_text(json.dumps(meta,indent=2)+'\n')
    return out


def join_source(parent,names,term):
    f,s=[('true','true'),('true','false'),('false','true'),('false','false')][parent['canonical_case']-1]
    node=parent['node']
    imports='\n'.join('import W40Compact'+n for n in names)
    return f'''import SplitCases
{imports}
namespace W40Scheduled_{node}
def cube : List W40PackedBoard.Lit := {cube_text(parent['prefix_units'])}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem outcome : W40SplitCases.Concludes {f} {s} cube := {term}
end W40Scheduled_{node}
#print axioms W40Scheduled_{node}.outcome
'''


def partition(parent,folder,work,threshold,prove):
    raw=(folder/'stage6.tree').read_bytes()
    cnf=folder/'core.cnf'
    if sha256(raw).hexdigest()!=parent['tree_sha256'] or sha256(cnf.read_bytes()).hexdigest()!=parent['shared_core_sha256']:
        raise ValueError('Parent input hash mismatch')
    raw_rows=cnf.read_text().splitlines()[1:]
    t=decode(raw);names=[];parts=[]
    def solve(tree,path,arg):
        if tree.rows<=threshold:
            name=parent['node']+'c'+arg
            dst=work/'parts'/name
            metadata=leaf_case(parent,raw_rows,tree,path,name,dst)
            try:record=prove(name,dst,metadata)
            except MemoryError:
                if not tree.literal:raise
            else:
                names.append(name);parts.append(record)
                return 'W40Scheduled_'+name+'.outcome'
        h=solve(tree.yes,[tree.literal]+path,arg+'1')
        n=solve(tree.no,[-tree.literal]+path,arg+'0')
        return f'(W40SplitCases.join {tree.literal-1} {h} {n})'
    term=solve(t,[],'r')
    return join_source(parent,names,term),parts
