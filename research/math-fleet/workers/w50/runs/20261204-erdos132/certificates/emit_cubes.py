"""Emit a Lean decision-DAG proof for one parent or a branch of one parent.

The leaf witness encoding remains byte-exact. A branch selection is a sequence
of 0..3 colours in decision order. Omit --path for the complete parent.
"""
import argparse
import json
import lzma
from pathlib import Path
from emit_level import load

p=Path(__file__).resolve().parent
cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('sites',type=int);cli.add_argument('parent',type=int);cli.add_argument('output',type=Path);cli.add_argument('--path',default='');cli.add_argument('--sparse',action='store_true',help='embed an exact local lookup for just the used global model IDs');cli.add_argument('--chunk',type=int,default=0,help='maximum concrete leaves per kernel reduction');a=cli.parse_args()
models=load();parents=[i for i,r in enumerate(models) if r[0]==a.sites-1 and r[1]];parent_no=parents.index(a.parent)
with lzma.open(p/f'cubes-{a.sites}.jsonl.xz','rt') as f:
    for _ in range(parent_no): next(f)
    root,leaves,nodes=json.loads(next(f))
path=list(map(int,a.path)); known='(fun _ => none)'; tags=[]
for c in path:
    if c not in range(4) or root<0: raise ValueError('selected path exits the tree')
    i,*children=nodes[root];known=f'(assign {known} {i} {c})';tags.append((i,c));root=children[c]
order=[];seen=set();words=set()
def visit(ref):
    if ref<0:words.add(leaves[-ref-1]);return
    if ref in seen:return
    seen.add(ref)
    for child in nodes[ref][1:]:visit(child)
    order.append(ref)
visit(root)
def term(r):return f'(Tree.leaf {leaves[-r-1]})' if r<0 else f'node{r}'
namespace=f'Erdos132.Coverage.ProofN{a.sites}P{a.parent}B{a.path or "root"}'
lines=['module','public import '+('CubeChunks' if a.chunk else 'CoverageCubes')]
if not a.sparse:lines.append('public import CoverageCatalogue')
lines+=['public section',f'namespace {namespace}', 'open Erdos132.Coverage Erdos132.Coverage.Cubes'+('' if a.sparse else ' Erdos132.Coverage.Catalogue'),'']
if a.sparse:
    ids=sorted({w&65535 for w in words}); total=len(models)
    def lookup(name,typ,values,fallback):
        lines.extend([f'@[expose] def {name} (i : Fin {total}) : {typ} :=', '  match i.val with'])
        lines.extend(f'  | {identifier} => {v}' for identifier,v in zip(ids,values));lines.extend([f'  | _ => {fallback}',''])
    lookup('sites','Nat',[models[i][0] for i in ids],0)
    lookup('codes','Nat',[models[i][2] for i in ids],0)
    lookup('admitted','Bool',['true' if (not models[i][1] or models[i][0]==a.sites) else 'false' for i in ids],'false')
    lines.append(f'@[expose] def eligible (_ : Nat) := admitted')
lines += [f'abbrev Parent := {models[a.parent][2]}',f'@[expose] def known : Partial {a.sites-1} := {known}','']
for idx in order:
    coord,*children=nodes[idx];lines.append(f'@[expose] def node{idx} : Tree {a.sites-1} := Tree.branch {coord} '+ ' '.join(map(term,children)))
lines += ['',f'@[expose] def tree : Tree {a.sites-1} := {term(root)}','']
if a.chunk:
    from functools import lru_cache
    @lru_cache(None)
    def leaf_count(r):return 1 if r<0 else sum(leaf_count(c) for c in nodes[r][1:])
    def proof(r,partial,path_key):
        name='checked'+path_key
        if leaf_count(r)<=a.chunk:
            tactic='by decide'
        else:
            coord,*children=nodes[r]
            proofs=[proof(child,f'(assign {partial} {coord} {c})',path_key+str(c)) for c,child in enumerate(children)]
            tactic='joinChecked '+' '.join(proofs)
        lines.extend(['set_option maxRecDepth 16000 in','set_option maxHeartbeats 0 in',f'theorem {name} : verify (by decide) sites codes (eligible {a.sites}) Parent {term(r)} {partial} = true := {tactic}'])
        return name
    proof(root,'known','')
else:
    lines+=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',f'theorem checked : verify (by decide) sites codes (eligible {a.sites}) Parent tree known = true := by decide']
lines.append('')
if path:
    lines += [f'theorem result (r : Fin {a.sites-1} → Fin 4) (h : Extends known r) : Cubes.Match sites codes (eligible {a.sites}) Parent r :=',
              f'  sound (by decide) sites codes (eligible {a.sites}) Parent tree known r checked h']
else:
    lines += [f'theorem result (r : Fin {a.sites-1} → Fin 4) : Cubes.Match sites codes (eligible {a.sites}) Parent r :=',
              f'  covers (by decide) sites codes (eligible {a.sites}) Parent tree checked r']
lines += ['','#print axioms result',f'end {namespace}'];a.output.write_text('\n'.join(lines)+'\n')
print(a.sites,a.parent,'path',tags,'decision nodes',len(order),'distinct leaves',len(words))
