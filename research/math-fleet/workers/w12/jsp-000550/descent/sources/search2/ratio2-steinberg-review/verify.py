"""Independent double-coset, projector, local-prime and easy-field verification."""
import argparse
import ast
import collections
import hashlib
import itertools
import json
import re
import subprocess
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
LANE=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'ratio2-rank-review'))
from orbits import G, PAIR, MATCHING, X0, marked, image, orbit, rels

BASE=LANE/'general/ratio2'
REL=BASE/'norm_relations.json'
CHAR=BASE/'field36-work/character.json'


def xorvec(v):
    out=0
    for x in v:out^=x
    return out


def rowbits(cols,x):
    return xorvec(v for i,v in enumerate(cols) if x>>i&1)


def prod(a,b):
    return [rowbits(a,m) for m in b]


def bits(ss):
    return [sum(1<<i for i in s) for s in ss]


def rank(cols):
    basis={}
    for z in cols:
        while z and z.bit_length() in basis:z^=basis[z.bit_length()]
        if z:basis[z.bit_length()]=z
    return len(basis)


def fixed(g,objs,action):
    return sum(action(g,v)==v for v in objs)


def permprod(a,b):
    return tuple(a[j] for j in b)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--gp',default='gp');gp=parser.parse_args().gp
    x=orbit(X0,marked);pa=orbit(PAIR,image);ma=orbit(MATCHING,image)
    fac=next(tuple(sorted(mm)) for mm in itertools.combinations(ma,5) if len(set(sum(mm,())))==15)
    fa=orbit(fac,image)
    simple=range(6)
    def m36(g,v):
        return image(g,v[0]),g[v[1]]
    l=orbit((fac,0),m36)
    parts=sorted({tuple(sorted((a,tuple(i for i in simple if i not in a)))) for a in itertools.combinations(simple,3)})
    chis=[]
    for g in G:
        ch=fixed(g,x,marked)-fixed(g,pa,image)-fixed(g,ma,image)+1
        sign=(-1)**sum(i>j for i,j in itertools.combinations(g,2))
        assert fixed(g,l,m36)==fixed(g,simple,image)+fixed(g,fa,image)-1+sign*(fixed(g,parts,image)-1)+ch
        chis.append(ch)
    assert chis[0]==16 and sum(c*c for c in chis)==720
    # A norm-one virtual character of positive degree is irreducible. Its
    # central idempotent is (1/45) times sum_g chi(g)g. Check convolution too.
    odd=[g for g,v in zip(G,chis) if v%2]
    assert len(odd)==144
    conv=collections.Counter(permprod(g,h) for g in odd for h in odd)
    assert {g for g,v in conv.items() if v%2}==set(odd)
    def central(dom,act):
        idx={v:i for i,v in enumerate(dom)}
        return [xorvec(1<<idx[act(g,v)] for g in odd) for v in dom]
    px=central(x,marked);pl=central(l,m36)
    assert not any(central(pa,image)) and not any(central(ma,image))
    assert prod(px,px)==px and prod(pl,pl)==pl and rank(px)==rank(pl)==16
    A=[bits(k) for k in rels(x,l,marked,m36)]
    B=[bits(k) for k in rels(l,x,m36,marked)]
    aligned=[]
    for i,a0 in enumerate(A):
        a=prod(pl,prod(a0,px))
        for j,b0 in enumerate(B):
            b=prod(px,prod(b0,pl))
            if prod(b,a)==px and prod(a,b)==pl:
                aligned.append([i,j,a[0],b[0]])
    assert aligned
    meta=json.loads(CHAR.read_text())
    seven=meta['degrees']['marked45']['other_from_small']
    objs={'one':((),image),'six':(0,image),'outer':(fac,image),'pair':(PAIR,image),'matching':(MATCHING,image)}
    tot=[0]*45
    for name,_a,_b,first in seven:
        ob,act=objs[name];dom=orbit(ob,act)
        cc=next(c for a in rels(x,dom,marked,act) for b in rels(dom,x,act,marked)
                for c in [prod(bits(b),bits(a))] if c[0]==first)
        tot=[z^r for z,r in zip(tot,cc)]
    assert tot==[m^(1<<j) for j,m in enumerate(px)]
    # Use exact polynomials and p-adic irreducible-factor counts, with
    # no degree-45 BNF or maximal-order calculation.
    shared=BASE/'shared45.txt'
    p45=next(l[20:] for l in shared.read_text().splitlines() if l.startswith('ABSOLUTE POLYNOMIAL '))
    assert re.fullmatch(r'[x0-9 *+\-^]+',p45)
    fields=LANE/'c/ratio2-brauer/fields.json'
    fs=json.loads(fields.read_text());pg=fs['pair']['poly'];mg=fs['matching']['poly'];small=fs['outer']['poly']
    init=f'p45={p45};p15=Polrev({pg});m15=Polrev({mg});oth=Polrev({small});\n'
    code=(HERE/'local.gp').read_text()
    run=subprocess.run([gp,'-fq','-s','650000000'],input=init+code,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    raw=run.stdout.splitlines()
    zz=[ast.literal_eval(v[7:]) for v in raw if v.startswith('COUNTS ')]
    assert len(zz)==3 and zz==[[27,4,27,4,9],[9,2,11,2,4],[11,3,9,2,4]]
    delta=[zz[0][i]-zz[1][i]-zz[2][i]+1 for i in range(5)]
    assert delta==[8,0,8,1,2] and sum(delta)==19
    srel=next(ast.literal_eval(z.removeprefix('OUTER S ')) for z in raw if z.startswith('OUTER S '))
    assert srel[0]==1 and max(srel[1])==1
    files=[Path(__file__),HERE/'local.gp',HERE.parent/'ratio2-rank-review/orbits.py',fields,CHAR,shared]
    print(json.dumps({'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
             'character_distribution':dict(sorted(collections.Counter(chis).items())),
             'central_idempotent_group_ring_terms_mod_2':len(odd),'rank_e45':rank(px),'rank_e36':rank(pl),'e_zero_on_both_degree15_permutation_modules':True,
             'projected_orbit_pair_witness':aligned[0],'easy_complement_columns_checked':45,
             'both_compounds_checked':[45,36],'infinity_and_S_place_counts':zz,
             'projected_unit_rank_contributions':delta,'projected_unit_squareclass_dimension':sum(delta),
             'outer_class_quotient_certified':srel[0],'outer_S_prime_class_bits':srel[1],
             'two_class_dimension_known':False},indent=2))


if __name__=='__main__':
    main()
