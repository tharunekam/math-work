"""Represent the rotated proof trees as ordinary Lean constructors, sharing common subtrees."""
import argparse
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES=('h1-long.tree','h2-long.tree','h3-long.tree','h4.tree')

def assemble(root):
    rows=[(0,0,0,1)]
    identifiers={}
    uses=Counter()
    roots=[]
    for name in NAMES:
        tokens=iter(map(int,(root/name).read_text().split()))
        def parse():
            value=next(tokens)
            if value==0:
                return 0
            yes,no=parse(),parse()
            if value<0:
                yes,no=no,yes
            key=(abs(value)-1,yes,no)
            if key not in identifiers:
                identifiers[key]=len(rows)
                rows.append((*key,rows[yes][3]+rows[no][3]))
                uses.update((yes,no))
            return identifiers[key]
        roots.append(parse())
        if next(tokens,None) is not None:
            raise ValueError('Incomplete tree')
    declarations=[]
    fragments=['z']
    names=0
    for i,(k,a,b,n) in enumerate(rows[1:],1):
        fragment='(s '+str(k)+' '+fragments[a]+' '+fragments[b]+')'
        if i in roots or len(fragment)>720 or (uses[i]-1)*(len(fragment)-5)>27:
            name='h'+str(1+roots.index(i)) if i in roots else 'n'+str(names)
            if i not in roots:
                names+=1
            declarations.append('def '+name+' : Tree := '+fragment[1:-1])
            fragment=name
        fragments.append(fragment)
    source='import PRows\nnamespace W40Literal\nopen W40PackedBoard\nprivate abbrev z := Tree.leaf\nprivate abbrev s := Tree.split\n'+'\n'.join(declarations)+'\nend W40Literal\n'
    counts=[rows[i][3] for i in roots]
    return source,counts,len(rows)-1,names
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--trees',type=Path,default=HERE.parent/'rotated')
    p.add_argument('--kernel-audit',type=Path)
    a=p.parse_args()
    src,counts,unique,helpers=assemble(a.trees)
    a.source.write_text(src)
    if a.kernel_audit:
        a.kernel_audit.write_text('import LiteralTrees\nopen W40Literal\n'+''.join(
            f'set_option maxRecDepth 16384 in\ntheorem count{i} : h{i}.count = {c} := by decide +kernel\n#print axioms count{i}\n' for i,c in enumerate(counts,1)))
    print('source_bytes',len(src.encode()),'counts',counts,'unique_splits',unique,'named_subtrees',helpers)
