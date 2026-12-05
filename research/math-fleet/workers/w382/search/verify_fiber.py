"""Produce and independently replay a branching certificate for one parity fiber."""
import argparse
import hashlib
import json
from pathlib import Path
from parity import bits, conflict_edges, linear_progressions


# Fausto Cariboni's one-based set, already formally checked by W128.
WITNESS = [1,2,3,5,6,8,9,10,15,16,17,19,30,34,35,37,38,39,43,45,
           46,48,50,63,64,66,67,68,72,74,75,77,78,79,83,85,86,88,89,90]


def initial(reverse):
    x = [90-i if reverse else i-1 for i in WITNESS]
    e = bits([i//2 for i in x if i%2==0]); o = bits([i//2 for i in x if i%2==1])
    assert e.bit_count()+o.bit_count()==40
    pairs = conflict_edges(e,45)
    forbidden = tuple(sorted({bits(row) for row in linear_progressions(45)} | {bits(pair) for pair in pairs}))
    assert not any(f & o == f for f in forbidden)
    assert not any(bits(row)&e == bits(row) for row in linear_progressions(45))
    return e,o,forbidden


def derive(forbidden, cap, width=45, selected=0, excluded=0):
    assert not selected & excluded and (selected | excluded) < 1<<width
    tree = []
    def visit(ones, avail):
        live = ones | avail
        reduced = {f & ~ones for f in forbidden if (f & live) == f}
        if 0 in reduced:
            tree.append(['conflict']); return
        if ones.bit_count() > cap:
            raise ValueError(f'counterexample in this fiber with moving mask {ones}')
        units = sum(r for r in reduced if r.bit_count()==1)
        avail &= ~units
        reduced = sorted((r for r in reduced if r & units == 0),key=lambda r:(r.bit_count(),r))
        used=0; disjoint=[]
        for r in reduced:
            if r & used == 0:
                used |= r; disjoint.append(r)
        if (ones|avail).bit_count()-len(disjoint) <= cap:
            tree.append(['bound',units,disjoint]);return
        score=[0]*width
        for r in reduced:
            weight=6//r.bit_count(); z=r
            while z:
                bit=z & -z; z ^= bit;score[bit.bit_length()-1]+=weight
        choices=[i for i in range(width) if avail>>i & 1]
        i=max(choices,key=lambda i:(score[i],-i));b=1<<i
        tree.append(['split',i,units]); visit(ones|b,avail^b);visit(ones,avail^b)
    visit(selected,((1<<width)-1) & ~(selected|excluded))
    return tree


def replay(tree, forbidden, cap, width=45, selected=0, excluded=0):
    assert not selected & excluded and (selected | excluded) < 1<<width
    it = iter(tree);visited=0
    def descend(ones, avail):
        nonlocal visited
        node=next(it);visited+=1
        if node==['conflict']:
            assert any((f & ones)==f for f in forbidden);return
        kind=node[0];units=node[1] if kind=='bound' else node[2]
        assert units & ~avail == 0
        z=units
        while z:
            b=z & -z;z^=b
            assert any(f & ~ones == b for f in forbidden)
        avail &= ~units
        if kind=='bound':
            taken=0
            for mask in node[2]:
                assert mask and not (mask & taken) and not (mask & ~avail)
                assert any(f & ~ones == mask for f in forbidden)
                taken|=mask
            assert ones.bit_count()+avail.bit_count()-len(node[2])<=cap;return
        assert kind=='split' and 0<=node[1]<width
        b=1<<node[1];assert avail & b
        descend(ones|b,avail^b);descend(ones,avail^b)
    descend(selected,((1<<width)-1) & ~(selected|excluded));assert next(it,None) is None
    return visited


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--reverse',action='store_true');p.add_argument('--out',type=Path,required=True);args=p.parse_args()
    e,o,forbidden=initial(args.reverse);cap=40-e.bit_count()
    tree=derive(forbidden,cap);n=replay(tree,forbidden,cap)
    txt=json.dumps(tree,separators=(',',':'))+'\n';args.out.write_text(txt)
    print(json.dumps({'even_mask':e,'even_points':e.bit_count(),'odd_witness':o,'maximum_odd_points':cap,'total':40,
      'cross_edges':len(forbidden)-315,'nodes':n,'splits':sum(row[0]=='split' for row in tree),
      'sha256':hashlib.sha256(txt.encode()).hexdigest(),'bytes':len(txt)},indent=2))
