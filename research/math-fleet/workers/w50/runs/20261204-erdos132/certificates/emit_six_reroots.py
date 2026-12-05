"""Emit finite proofs that each recorded six-site relabelling decreases the catalogue root."""
import argparse
from pathlib import Path


def complete_word(word):
    image = {(word >> (16+4*i)) & 15 for i in range(6)}
    missing, = set(range(7)) - image
    if (word >> 40) & 15:
        raise ValueError('seventh position is already occupied')
    perm = [(word >> (52+2*c)) & 3 for c in range(4)]
    inverse = sum(perm.index(c) << (2*c) for c in range(4))
    return word | (missing << 40), inverse


def emit(root, records, out):
    for page, start in enumerate(range(0,len(records),24)):
        rows = records[start:start+24]
        name = f'Reroot{root}Page{page}'
        ns = f'Erdos132.Coverage.RerootCertificates.R{root}P{page}'
        code = ['module','public import ProjectionRerootCatalog','public section',f'namespace {ns}',
                'open Erdos132.Coverage.ProjectionRerootCatalog',
                'set_option maxRecDepth 8192','set_option maxHeartbeats 0']
        for x,j,w in rows:
            full,inv = complete_word(w)
            code += [f'@[expose] def e{x} : Entry := ⟨{root},{j},{x},{full},{inv}⟩',
                     f'theorem ok{x} : check e{x}=true := by decide']
        names = [x for x,j,w in rows]
        code += ['@[expose] def entries : List Entry := ['+','.join(f'e{x}' for x in names)+']']
        proof = 'rfl'
        for x in reversed(names): proof = f'Bool.and_eq_true_iff.mpr ⟨ok{x},{proof}⟩'
        code += ['theorem all_checked : entries.all check = true := '+proof,f'end {ns}',f'#print axioms {ns}.all_checked']
        (out/(name+'.lean')).write_text('\n'.join(code)+'\n')
        yield name


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('witnesses',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int,default=5524)
    a = p.parse_args()
    data = {}
    with a.witnesses.open() as src:
        for s in src:
            r,x,kind,*rest = s.split()
            r=int(r)
            if kind=='D' and a.first<=r<=a.last:
                child,word=map(int,rest)
                data.setdefault(r,[]).append((int(x),child,word))
    a.output.mkdir(parents=True,exist_ok=True)
    order=[]
    for r,records in sorted(data.items()):
        order.extend(emit(r,sorted(records),a.output))
    (a.output/'reroot-pages.order').write_text('\n'.join(order)+'\n')
    print(len(order),'Lean pages;',sum(map(len,data.values())),'decreasing profiles')


if __name__=='__main__':
    main()
