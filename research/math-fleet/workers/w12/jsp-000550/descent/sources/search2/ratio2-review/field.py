"""Certify the complete root-field quotient and distinct images in the unordered-pair field."""
import argparse
import ast
import hashlib
import itertools
import json
import math
import subprocess
from fractions import Fraction
from pathlib import Path

HERE=Path(__file__).resolve().parent
S=(2,3,5,509)
RED=(10,4,0,-10,10,0,1)
RATIONAL=(-1,2,3,5,509)


def parity(x):
    return x.bit_count()%2


def bitrow(bits):
    return sum((b%2)<<i for i,b in enumerate(bits))


def basis(masks):
    rows={}
    for z in masks:
        while z and z.bit_length()-1 in rows:
            z^=rows[z.bit_length()-1]
        if z:
            rows[z.bit_length()-1]=z
    return rows


def coordinates(row_masks,rhs,n):
    assert len(basis(row_masks))==n
    yy=bitrow(rhs)
    res=[m for m in range(1<<n) if bitrow(parity(m&r) for r in row_masks)==yy]
    assert len(res)==1
    return res[0]


def prime(p):
    return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))


def evaluate(co,root,p):
    v=0
    for c in reversed(co):
        v=(v*root+c)%p
    return v


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--gp',default='gp')
    gp=parser.parse_args().gp
    src=HERE/'field.gp'
    run=subprocess.run([gp,'-fq',str(src)],capture_output=True,text=True,check=True)
    assert not run.stderr,run.stderr
    data={}
    for line in run.stdout.splitlines():
        typ,rest=line.split(' ',1)
        data.setdefault(typ,[]).append(rest)
    g=[ast.literal_eval(s) for s in data['BASIS']]
    assert len(g)==13
    allg=g+[[1,[a]] for a in RATIONAL]
    norms=[Fraction(n) for n in data['NORM']]
    ncols=[]
    for a in norms:
        assert a>0
        z=a.numerator*a.denominator
        code=0
        for i,p in enumerate(S):
            while z%p==0:
                z//=p
                code^=1<<i
        assert z==1
        ncols.append(code)
    assert len(ncols)==18 and all(n==0 for n in ncols[13:])
    norm_rows=[bitrow(v>>i&1 for v in ncols[:13]) for i in range(4)]
    assert len(basis(norm_rows))==4
    ker=[m for m in range(8192) if all(parity(r&m)==0 for r in norm_rows)]
    assert len(ker)==512
    character_rows=[bitrow(ast.literal_eval(s)) for s in data['VAL']]
    pair_tests=[]
    sep=[]
    unitden=math.prod(v[0] for v in allg)
    for p in range(7,200):
        if not prime(p) or p in S or unitden%p==0:
            continue
        roots=[r for r in range(p) if evaluate(RED,r,p)==0]
        vals={}
        for r in roots:
            residues=[evaluate(poly,r,p)*pow(den,-1,p)%p for den,poly in allg]
            assert all(residues)
            row=bitrow(int(pow(z,(p-1)//2,p)!=1) for z in residues)
            vals[r]=row
            if len(basis([t&8191 for t in character_rows]+[row&8191]))>len(basis([t&8191 for t in character_rows])):
                character_rows.append(row)
                sep.append([p,r])
        for r,s in itertools.combinations(roots,2):
            qrow=vals[r]^vals[s]
            assert qrow>>13==0
            pair_tests.append([p,r,s,qrow])
    # Keep an independent subset. The last five columns are then exactly recovered.
    rows=[]
    for row in character_rows:
        if len(basis([r&8191 for r in rows]+[row&8191]))>len(rows):
            rows.append(row)
    assert len(rows)==13
    rat=[coordinates([r&8191 for r in rows],[r>>(13+j)&1 for r in rows],13) for j in range(5)]
    assert len(basis(rat))==5 and all(m in ker for m in rat)
    start=rat[:]
    for m in ker:
        if len(basis(start+[m]))>len(start):
            start.append(m)
    assert len(start)==9
    quotient=start[5:]
    pair_witness=[]
    qr=[]
    for p,r,s,row in pair_tests:
        val=bitrow(parity(row&m) for m in quotient)
        assert not any(parity(row&m) for m in rat)
        if len(basis(qr+[val]))>len(qr):
            qr.append(val)
            pair_witness.append([p,r,s,val])
    assert len(qr)==4
    distinct={bitrow(parity(m&r) for r in qr) for m in range(16)}
    assert distinct==set(range(16))
    discs=ast.literal_eval(data['DISCRIMINANTS'][0])
    assert discs[2]==-407200000
    for disc in discs:
        a=abs(disc)
        for p in S:
            while a%p==0:
                a//=p
        assert a==1
    gall=dict(ast.literal_eval(v) for v in data['GALOIS'])
    assert [sorted(gall[p]) for p in (7,13,71)]==[[6],[1,5],[1,2,3]]
    print(json.dumps(dict(inputs={s.name:hashlib.sha256(s.read_bytes()).hexdigest() for s in (src,Path(__file__))},
        discriminants=discs,galois_types={p:gall[p] for p in (7,13,71)},
        theta=ast.literal_eval(data['THETA'][0]),basis=g,finite_S_primes=ast.literal_eval(data['SCHARS'][0]),
        global_dimension=13,norm_rows=norm_rows,norm_kernel_dimension=9,rational_basis_masks=rat,
        quotient_basis_masks=quotient,extra_global_residue_checks=sep,pair_image_witnesses=pair_witness,
        number_of_distinct_pair_norm_squareclasses=16),indent=2))


if __name__=='__main__':
    main()
