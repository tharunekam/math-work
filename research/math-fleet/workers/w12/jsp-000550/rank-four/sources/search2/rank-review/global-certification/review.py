#!/usr/bin/env python3
"""NF-only certification of the field tower, five norm-index pivots and good reduction."""
import argparse
import ast
import hashlib
import json
import math
import re
import subprocess
from fractions import Fraction
from pathlib import Path


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--gp',default='gp');args=parser.parse_args()
    here=Path(__file__).resolve().parent;lane=here.parents[2]
    rank=lane/'general'/'rank43'
    pivfile=rank/'ambiguous_pivots.txt'; fieldfile=lane/'general'/'norm43_field.txt'
    rootsfile=lane/'search2'/'cover-review'/'control-roots.json'
    piv=[p.split(' element ')[1] for p in pivfile.read_text().splitlines() if p.startswith('pivot ')]
    assert len(piv)==5 and all(re.fullmatch(r'[0-9y^* /+\-]+',p) for p in piv)
    theta=next(line[8:] for line in fieldfile.read_text().splitlines() if line.startswith('theta43 '))
    assert re.fullmatch(r'Mod\([0-9x^* ,/+\-]+\)',theta)
    dh=json.loads(rootsfile.read_text())
    def pol(v):
        d,nums=v
        return 'Mod(('+'+'.join(f'({a})*x^{i}' for i,a in enumerate(nums))+f')/{d},x^6-6*x^4-6*x^3+54*x^2-12*x+14)'
    p,q,mask,r=next(row for row in dh['control_roots'] if row[:2]==[18,17])
    assert mask==197633
    init='pivotpol=['+','.join(piv)+'];\ntheta43v='+theta+';\n'
    init+='delta='+('*'.join(pol(v) for j,v in enumerate(dh['field_basis']) if mask>>j&1))+';\n'
    aq,bq=map(pol,dh['quadratic_coefficients'])
    init+=f'scale43={pol(r)}; d0=(27*18)^2+({aq})*27*18*17+({bq})*17^2;\n'
    localfile=rank/'locals18.txt';loc=localfile.read_text().splitlines()
    gen=[s.split(' ',3)[3] for s in loc if s.startswith('EXPLICIT UNIT ')]
    assert len(gen)==42 and all(re.fullmatch(r'[0-9y^* /+\-]+',x) for x in gen)
    wits=[s.removeprefix('WITNESSES ') for s in loc if s.startswith('WITNESSES ')]
    assert len(wits)==15 and all(re.fullmatch(r'[0-9x^* /+\-\[\],]+',x) for x in wits)
    model=(rank/'modelchange.txt').read_text().splitlines()[-1]
    assert re.fullmatch(r'[0-9x^* /+\-\[\],]+',model)
    checks=[];normchecks=[]
    for s in loc:
        if s.startswith('valuation row '):checks.append([0,int(s.split()[2])])
        elif s.startswith('character row '):checks.append(ast.literal_eval(s.split(' mask ')[0].removeprefix('character row ')))
        elif s.startswith('norm character '):normchecks.append(ast.literal_eval(s.split(' mask ')[0].removeprefix('norm character ')))
    init+='rawgens=['+','.join(gen)+'];\nabsc=['+','.join(wits)+'];\nchgmodel='+model+';\n'
    init+=f'tests43={checks};nchecks={normchecks};\n'
    gp_input=init+(here/'review.gp').read_text()+'\n'+(here/'local_replay.gp').read_text()
    run=subprocess.run([args.gp,'-fq','-s','500000000'],input=gp_input,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    assert not run.stderr,run.stderr
    readout=run.stdout.splitlines()
    single={'DISCS','SPLITTING','COLUMNS','NORMDISC','TWIST','KUMMER','MINKCOUNT','LOCALDEGS','MEMBERS'}
    out=dict(line.split(' ',1) for line in readout if line.split()[0] in single)
    assert set(out)==single
    cols=ast.literal_eval(out['COLUMNS']);assert len(cols)==5
    images=set()
    for k in range(32):
        bits=tuple(sum(v[j] for i,v in enumerate(cols) if k>>i&1)%2 for j in range(6))
        assert sum(bits)%2==0
        images.add(bits)
    assert len(images)==32
    df,dm=ast.literal_eval(out['DISCS']);assert abs(dm)==80*df**2
    mink2=abs(df)*Fraction(400,314)**6*Fraction(math.factorial(9),9**9)**2
    assert mink2<190000**2
    pf=rank/'minkowski9.txt'
    assert 'MINKOWSKI CERTIFIED 190000 principal ideals 17140' in pf.read_text()
    localfile=rank/'locals18.txt'; loc=localfile.read_text().splitlines()
    def readrows(prefix):
        return [int(s.split(' mask ')[1]) for s in loc if any(s.startswith(p) for p in prefix)]
    def rowrank(rr):
        base={}
        for z in rr:
            while z and z.bit_length() in base:z^=base[z.bit_length()]
            if z:base[z.bit_length()]=z
        return len(base)
    basisrows=readrows(('valuation row ','character row '))
    normrows=readrows(('norm character ',))
    localrows=readrows(('new local constraint ',))
    assert len(basisrows)==rowrank(basisrows)==42
    assert len(normrows)==rowrank(normrows)==18
    assert rowrank(normrows+localrows)==38
    assert [int(s.split()[2]) for s in loc if s.startswith('verified member ')]==list(range(1,43))
    localdegs=ast.literal_eval(out['LOCALDEGS'])
    reported=[ast.literal_eval(s.removeprefix('LOCAL exact ')) for s in loc if s.startswith('LOCAL exact ')]
    assert sorted(localdegs)==sorted(v[:4] for v in reported)
    kernel=next(s.removeprefix('kernel [').removesuffix(']') for s in loc if s.startswith('kernel ['))
    bycols=list(zip(*[[int(v) for v in r.split(',')] for r in kernel.split(';')]))
    ker=[sum(x<<i for i,x in enumerate(v)) for v in bycols]
    indep=[int(s.split()[1]) for s in readout if s.startswith('INDEP ')]
    observednorm=[int(s.split()[1]) for s in readout if s.startswith('NORMCHECK ')]
    assert indep==basisrows and observednorm==normrows
    blocks=[ast.literal_eval(s.removeprefix('LOCMATRIX ')) for s in readout if s.startswith('LOCMATRIX ')]
    degrees={(p,i):d for p,i,h,d in localdegs}
    offset=0;pointcols=[];genvectors=[0]*42
    for p,i,bwidth,pointbits,gbits in blocks:
        assert rowrank(pointbits)==len(pointbits)==degrees[p,i] and len(gbits)==42
        assert max(pointbits+gbits)<2**bwidth
        pointcols.extend(w<<offset for w in pointbits)
        genvectors=[old|(w<<offset) for w,old in zip(gbits,genvectors)]
        offset+=bwidth
    for i in range(42):
        normcode=sum(((r>>i)&1)<<j for j,r in enumerate(normrows))
        genvectors[i]|=normcode<<offset
    blockrank=rowrank(pointcols+genvectors)-rowrank(pointcols)
    assert len(blocks)==15 and blockrank==38
    for v in ker:
        z=0
        for i,g in enumerate(genvectors):
            if v>>i&1:z^=g
        assert rowrank(pointcols+[z])==rowrank(pointcols)
    assert rowrank(ker)==4 and all((r&v).bit_count()%2==0 for v in ker for r in normrows+localrows)
    assert ast.literal_eval(out['SPLITTING'])[:3]==[18,3,33]
    files=[Path(__file__),here/'review.gp',pivfile,fieldfile,rootsfile,pf,rank/'minkowski9.gp',localfile,
           rank/'membership18.gp',rank/'sunits18.gp',rank/'maps18.gp',rank/'locals18.gp',here/'local_replay.gp',rank/'modelchange.txt']
    print(json.dumps(dict(source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                          nf_only_checks=out,distinct_norm_characters=len(images),
                          upper_bound_squared_for_minkowski=str(mink2),
                          recomputed_row_ranks=[rowrank(basisrows),rowrank(normrows),rowrank(normrows+localrows)],
                          independent_kernel_masks=ker, independent_full_direct_sum_codimension=blockrank,
                          actual_local_point_witnesses=sum(len(b[3]) for b in blocks)),indent=2))


if __name__=='__main__':main()
