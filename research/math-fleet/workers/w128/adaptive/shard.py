"""Generate separately compilable chunks for an integer affine dual tree."""
from pathlib import Path
from bench import prepare
import argparse, json


def emit(root, n, bound, bank, tree, name, leaf_size=5, batch_size=6):
    rows = prepare(n, bank)
    root.mkdir(exist_ok=True)
    bank_lean = 'verifiedBank' if bank == 'verified' else 'bankWith32'
    shared = f'ConditionalBranch {bank_lean} {n} {bound}'
    namespace = 'FourTermInterval.AffineCover.' + name
    def leaf_count(t):
        return leaf_count(t[2])+leaf_count(t[3]) if t[0]=='s' else 1

    def lean_tree(t, indent=4):
        if t[0]=='s':
            sep='\n'+' '*indent
            return f'(.split {t[1]}{sep}{lean_tree(t[2],indent+2)}{sep}{lean_tree(t[3],indent+2)})'
        if t[0]=='c':
            denom, weighted = 0, [(t[1],1)]
        else:
            _, denom, weighted = t
        items=[]
        for ix,price in weighted:
            _,w,q,a,d = rows[ix]
            items.append(f'⟨{a},{d},{w},{w-q},{price}⟩')
        return f"(.dual {denom} [{', '.join(items)}])"

    groups=[]
    def split(t,yes,no):
        if leaf_count(t)<=leaf_size:
            key=f'check{len(groups)}'
            y=str(yes).replace(' ','');z=str(no).replace(' ','')
            groups.append(f'private def t{len(groups)} : Certificate :=\n  {lean_tree(t)}\n\n'
                          f'theorem {key} : {shared} {y} {z} :=\n'
                          f'  branch_leaf t{len(groups)} (by decide +kernel)')
            return key
        a=split(t[2],[t[1],*yes],no)
        b=split(t[3],yes,[t[1],*no])
        return f'(branch_split {t[1]} {a} {b})'

    composition=split(tree,[],[])
    modules=[]
    for first in range(0,len(groups),batch_size):
        module=f'{name}Part{first//batch_size:03}'
        body=['import ShardedCover',f'namespace {namespace}', 'set_option maxHeartbeats 0\nset_option maxRecDepth 32768',
              *groups[first:first+batch_size],f'end {namespace}']
        (root/(module+'.lean')).write_text('\n\n'.join(body)+'\n')
        modules.append(module)
    body=['\n'.join('import '+m for m in modules),f'namespace {namespace}', 'set_option maxHeartbeats 0\nset_option maxRecDepth 32768',
          f'theorem joined : {shared} [] [] :=\n  {composition}']
    if bank_lean=='verifiedBank':
        body.extend([f'theorem upperBound {{s : Nat → Bool}} (h : Free s {n}) : count s 0 {n} ≤ {bound} :=\n'
                     '  joined verifiedBank_sound s h (by simp) (by simp)'])
    else:
        body.extend([f'theorem upperAfter32 (h32 : ∀ s : Nat → Bool, Free s 32 → count s 0 32 ≤ 18)\n'
                     f'    {{s : Nat → Bool}} (h : Free s {n}) : count s 0 {n} ≤ {bound} :=\n'
                     '  joined (bankWith32_sound h32) s h (by simp) (by simp)'])
    body.extend(['#print axioms joined',f'end {namespace}'])
    (root/(name+'.lean')).write_text('\n\n'.join(body)+'\n')
    return len(groups),len(modules)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int);p.add_argument('bound',type=int);p.add_argument('bank');p.add_argument('tree');p.add_argument('name')
    p.add_argument('--leaf-size',type=int,default=5);p.add_argument('--batch-size',type=int,default=6)
    a=p.parse_args();here=Path(__file__).parent
    result=emit(here/a.name,a.n,a.bound,a.bank,json.loads((here/a.tree).read_text()),a.name,a.leaf_size,a.batch_size)
    print('terminal subtrees and independent Lean modules',result)
