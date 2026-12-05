"""Assemble the complete reflected-pair submission and the exact conditional bridge."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json,lzma,re,subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent
RUN=HERE.parent
R=RUN.parent
STEM='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1'
FILENAME=STEM+'.H1.lean'
NS='OMA.R_'+STEM.replace('.','_')

def strip(s):
    return '\n'.join(x for x in s.splitlines() if not x.startswith(('import ','#print ')))+'\n'
def body(p):return strip(p.read_text())
def pack(vs,width):
    w=1
    for x in reversed(vs):w=(w<<width)|x
    return w
def balance(items,op):
    if len(items)==1:return items[0]
    mid=len(items)//2
    return f'({op} {balance(items[:mid],op)} {balance(items[mid:],op)})'

def build_cover(forest,assumptions):
    tri=list(combinations(range(16),3));nodes=forest['nodes'];order=[]
    def split(i,yes,no):
        x,y,z=tri[i-1]
        return f'(.split ({x},{y},{z}) {yes[0]} {no[0]})',f'⟨{yes[1]},{no[1]}⟩'
    def tree(n):
        r=nodes[n]
        if r['status']=='solved':order.append(int(n[1:]));return '(.leaf false)','True.intro'
        yes,no=sorted(r['children'],key=lambda x:-nodes[x]['units'][-1]);return split(r['split_variable'],tree(yes),tree(no))
    a,b,c,d=map(tree,forest['roots']);t,proof=split(557,split(541,a,b),split(457,c,d))
    assert len(order)==len(set(order))==150
    pairs=[tuple(int(k[1:]) for k in ln.split()[:2]) for ln in assumptions.read_text().splitlines()]
    assert len(pairs)==1899 and pairs==sorted(pairs)
    routes=[0]*len(nodes);off=0
    for n in range(len(nodes)):
        adj=[b for a,b in pairs if a==n]
        if adj:routes[n]=(pack(adj,9)<<11)+off
        off+=len(adj)
    cub=['set_option maxRecDepth 16384 in','def tree : Plan := '+t,'set_option maxRecDepth 16384 in',
         'theorem emptyTree : Needed Target tree [] := '+proof,
         'def routes : Array Nat := #['+','.join(map(hex,routes))+']']
    # Each closed coverage equality has ten left cells and all 150 right cells.
    chunks=[order[i:i+10] for i in range(0,150,10)]
    for i,group in enumerate(chunks):cub.append(f'def nodes{i} : List Nat := ['+','.join(map(str,group))+']')
    def append(expr):
        if len(expr)==1:return expr[0]
        m=len(expr)//2;return '('+append(expr[:m])+' ++ '+append(expr[m:])+')'
    cub+=['def nodes := '+append(['nodes'+str(i) for i in range(len(chunks))]),'set_option maxRecDepth 16384 in',
          'set_option maxHeartbeats 4000000 in','theorem paths : dropped tree [] = nodes.map cube := by decide +kernel']
    checks=['def rowCovered (n : Nat) := nodes.all (ruled n)',
            'private theorem both {a b : List Nat} (x : a.all rowCovered = true) (y : b.all rowCovered = true) : (a++b).all rowCovered = true := by rw [List.all_append,x,y]; rfl']
    for i in range(len(chunks)):
        checks+=['set_option maxRecDepth 16384 in','set_option maxHeartbeats 4000000 in',
                 f'theorem cover{i} : nodes{i}.all rowCovered = true := by decide +kernel']
    checks+=['theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := '+balance(['cover'+str(i) for i in range(len(chunks))],'both')]
    return (HERE/'Cover.lean.in').read_text().replace('@@CUBES@@','\n'.join(cub)).replace('@@CHECK_COVER@@','\n'.join(checks))

def prelude(standalone):
    # Reproduce the original proof semantics from the durable generator. Only
    # the Boolean clause evaluator is needed here from its original Std import.
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)/'Sem.lean';subprocess.run([sys.executable,RUN/'rup/semantic_base.py',tmp],check=True)
        sem=strip(tmp.read_text().split('namespace W40LeafSemantic',1)[0])
    sem=sem.replace('Std.Sat.CNF.Clause.eval','W40Certificate.CNF.Clause.eval')
    intro='import Init\n' if standalone else 'import OMAReductions.R_'+STEM.replace('.','_')+'\n'
    intro+='namespace W40Certificate\ndef CNF.Clause.eval {α : Type} (v : α → Bool) (c : List (α × Bool)) := c.any fun l => v l.1 == l.2\nend W40Certificate\n'
    return intro+sem

def bind_official():
    # Enumerate the proof obligations through a finite list and bind each concrete proof.
    defs=[];hs=[]
    for i in range(80):
        defs+=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 50000000 in',
               f'theorem W40FullPairs.pass{i} : W40FullPairs.block {i} = true := by decide +kernel']
        hs.append(f'W40FullPairs.pass{i}')
    defs+=['namespace W40FullPairs','private theorem cons_yes {p : Nat → Bool} {x : Nat} {xs : List Nat} (h : p x = true) (t : xs.all p = true) : (x::xs).all p = true := by simp only [List.all_cons,h,t,Bool.and_self]',
           'set_option maxRecDepth 16384 in','theorem passed : Passed := by','  intro j hj',
           '  have yes : (List.range 80).all block = true :=',
           '    '+''.join('(cons_yes '+h+' ' for h in hs)+'rfl'+')'*len(hs),
           '  exact List.all_eq_true.mp yes j (List.mem_range.mpr hj)','end W40FullPairs',
           f'theorem OMA.solution : {NS}.H1 := W40FullCover.exactTarget W40FullPairs.passed']
    return '\n'.join(defs)+'\n'

def main():
    p=ArgumentParser(description=__doc__);p.add_argument('tree',type=Path);p.add_argument('assumptions',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--mode',choices=['official','conditional','standalone','standalone-common','cover','common'],default='official')
    a=p.parse_args();mode=a.mode;stand=mode.startswith('standalone');forest=json.loads(a.tree.read_bytes())
    cov=build_cover(forest,a.assumptions)
    if mode=='cover':
        a.output.write_text('import Entries\n'+cov);return
    src=prelude(stand)
    selected=(RUN/'reflection-pairs/Selected61.lean').read_text().split('namespace W40PairPilot')[0]
    # Paths and literal semantics are shared; the 61-pair proof table is separate.
    pre=selected.split('namespace W40Pairs61',1)[0]
    src+=body(RUN/'reflection/Reflection.lean')+body(RUN/'reflection/Certificate.lean')+strip(pre)
    for name in ['BranchCheck','InferProgram','NumericSearch','Filter']:
        src+=body(RUN/f'reflection-program/{name}.lean')
    src+=strip(lzma.decompress((RUN/'reflection-program/Filter64_400000.lean.xz').read_bytes()).decode())
    src+=(HERE/'Entries.lean.in').read_text()
    if mode.endswith('common'):a.output.write_text(src);return
    src+=cov
    if stand:
        reduction=(R/'checker/inputs/reductions'/(STEM+'.lean')).read_text()
        h1=reduction[reduction.index('def H1 : Prop :='):].split('\n/--',1)[0]
        src+='\nnamespace '+NS+'\n'+h1+'\nend '+NS+'\n'
    src+=f'theorem W40FullCover.exactTarget (passes : W40FullPairs.Passed) : {NS}.H1 := W40FullCover.cover passes\n'
    if mode=='official':src+=bind_official()
    else:src+='#print axioms W40FullCover.exactTarget\n'
    a.output.write_text(src)
if __name__=='__main__':main()
