"""Replay a symmetry transcript and generate a Lean shared-constructor tree.

The little-endian u16 preorder wire format uses tokens 0..34 for dead points,
35..69 for dead lines; 70+((sym*35+p)*35+l) is a split (0<=sym<=8),
followed by its true child and false-orbit child. 65535 marks a model leaf;
the .models sidecar lists its 35 packed adjacency rows in traversal order.
"""
import argparse
from array import array
import json
from pathlib import Path
import sys
from dead_transcript import ACTIVE, State, bits, lean_list, tail_lists, trees


def checked_orbit(state,p,l,sym):
    if sym==0:
        return [(p,l)]
    if not 1<=sym<=8:
        raise ValueError('invalid symmetry code')
    side=int(sym<=4)
    size=1<<((sym-1)%4+1)
    v=l if side else p
    if v>=16:
        raise ValueError('block is not a tree-leaf block')
    base=v//size*size
    edges=[]
    for u in range(base,base+size):
        if (state.a[side][u] != 1<<((23 if side else 16)+u//2)
            or state.f[side][u] !=state.f[side][v]):
            raise ValueError('symmetry block is not invariant')
        edges.append((p,u) if side else (u,l))
    return edges


def read_tree(mask,path,classifier):
    tokens=array('H')
    with open(path,'rb') as f:
        tokens.frombytes(f.read())
    if sys.byteorder!='little':
        tokens.byteswap()
    it=iter(tokens)
    models=iter(path.with_suffix('.models').read_text().splitlines())
    nodes={}
    counts={'nodes':0,'sym_splits':0,'depth':0,'models':0}
    def intern(node):
        if node not in nodes:
            nodes[node]=len(nodes)
        return nodes[node]
    def visit(s,depth):
        t=next(it)
        counts['nodes']+=1
        counts['depth']=max(counts['depth'],depth)
        if t<70:
            side,v=divmod(t,35)
            room=sum(1<<i for i in bits(ACTIVE) if s.a[1-side][i].bit_count()<3)
            if not s.inspect(side,v,room)[0]:
                raise ValueError(('dead-side check failed',side,v))
            return intern(('deadPoint' if side==0 else 'deadLine',v))
        if t==65535:
            matrix=tuple(map(int,next(models).split()))
            if tuple(s.a[0])!=matrix:
                raise ValueError('model did not serialize the actual state')
            counts['models']+=1
            return intern(('model',matrix))
        code,l=divmod(t-70,35)
        sym,p=divmod(code,35)
        if not (1<<p & ACTIVE and 1<<l & ACTIVE):
            raise ValueError('split endpoints are inactive')
        counts['sym_splits']+=sym>0
        orbit=checked_orbit(s,p,l,sym)
        yes,_=s.branches(p,l)
        # The state on the negative branch forbids every positive orbit image.
        f=(s.f[0].copy(),s.f[1].copy())
        for a,b in orbit:
            f[0][a] |= 1<<b
            f[1][b] |= 1<<a
        no=State(s.a,f)
        lhs=visit(yes,depth+1)
        rhs=visit(no,depth+1)
        return intern(('split',p,l,lhs,rhs) if sym==0 else ('symSplit',p,l,sym,lhs,rhs))
    root=visit(State.of(trees(classifier),mask),0)
    if next(it,None) is not None or next(models,None) is not None:
        raise ValueError('trailing transcript')
    return nodes,root,counts


def lean(mask,nodes,root):
    name=f'symMask{mask}'
    lines=['import ClassifierSym','','namespace Cage70.Checker','',f'def {name} : Cert :=']
    for node,i in nodes.items():
        tag,*args=node
        if tag=='model':
            raise ValueError('certificate rendering needs a checked model witness')
        if tag.endswith('plit'):
            nums=[str(v) for v in args[:-2]]
            ns=['n'+str(v) for v in args[-2:]]
            rhs='.'+tag+' '+' '.join(nums+ns)
        else:
            rhs='.'+tag+' '+str(args[0])
        lines.append(f'  let n{i} : Cert := {rhs}')
    lines.append(f'  n{root}')
    a,b=tail_lists(mask)
    lines+=['',f'def {name}Edges : List (ℕ × ℕ) := '+lean_list(a),
            f'def {name}Absent : List (ℕ × ℕ) := '+lean_list(b),
            '','set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
            f'theorem {name}_checked (b c : Models) :',
            f'    checkFrom b c {name} {name}Edges {name}Absent = true := by',
            '  rfl','','end Cage70.Checker','']
    return '\n'.join(lines)


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('mask',type=int)
    cli.add_argument('tokens',type=Path)
    cli.add_argument('--classifier',type=Path,default=Path(__file__).resolve().parent.parent/'checker/Classifier.lean')
    cli.add_argument('--out',type=Path)
    a=cli.parse_args()
    ns,root,counts=read_tree(a.mask,a.tokens,a.classifier)
    if a.out:
        a.out.write_text(lean(a.mask,ns,root))
    print(json.dumps({'mask':a.mask,**counts,'dag_nodes':len(ns)}))

if __name__=='__main__':
    main()
