"""Independently certify the marked subgroup and all real-log and generalized-Pell bounds."""
from fractions import Fraction
from pathlib import Path
from math import isqrt,prod
from time import sleep
import argparse,gzip,json
from census_height import verified_model
from check_archimedean_9932 import angles_and_period, verify_lattice, ctx
from local_rank import insert
from integral_classes import mask
import w10_follow,pell_fibers
root=Path(__file__).resolve().parent

def lower_rank(abc,points,factors):
    a,b,c=abc;rs=[-a*b,-a*c,-b*c];S=[-1]+[p for p,e in factors]; piv={};words=[]
    for x,y in [(rs[0],0),(rs[1],0)]+[(Fraction(x),Fraction(y)) for x,y in points]:
        assert y*y==prod(x-e for e in rs)
        pair=[mask(x-e if x!=e else prod(e-z for z in rs if z!=e),S) for e in rs[:2]]
        word=pair[0]+(pair[1]<<len(S));words.append(word);insert(piv,word)
    return len(piv)-2,words

def main(part,count):
    models=json.loads((root/'prescribed-height-inputs.json').read_text())+json.loads((root/'prescribed-last-inputs.json').read_text())+json.loads((root/'prescribed-finish-inputs.json').read_text());assert len(models)==len({tuple(m['abc']) for m in models})==397
    w10_follow.records=pell_fibers.records
    file=root/f'prescribed-verified-{part}.jsonl';done={tuple(json.loads(s)['abc']) for s in file.read_text().splitlines()} if file.exists() else set()
    with file.open('a',buffering=1) as dest:
        for m in models[part::count]:
            abc=m['abc'];r=m['rank'];name='-'.join(map(str,abc))+'.json.gz';z=root/'prescribed-projections'/name
            if tuple(abc) in done:continue
            while not z.exists():sleep(.5)
            L=json.loads(gzip.decompress((root/'prescribed-lattices'/name).read_bytes()));proj=json.loads(gzip.decompress(z.read_bytes()));assert L['abc']==proj['abc']==abc and r==L['rank'];b1,b2=L['runs'];p=13*r+3;assert [b1['heightDigits'],b2['heightDigits']]==[p+102,p+2]
            ctx.prec=(b1['scaleDigits']+100)*4;angles,period=angles_and_period(abc,m['points']);assert period*10**8>1
            for run in (b1,b2): verify_lattice(run,angles)
            cutoff=lambda b:2*(p+8+b['scaleDigits']-b['heightDigits']);assert cutoff(b1)<4000;ex=cutoff(b2);assert ex==L['originalInputExponent']==proj['boundExponent']
            rank,words=lower_rank(abc,m['points'],m['delta_factors']);assert rank<=r
            repeat=w10_follow.search(abc,10**ex,10**8);assert repeat['status']==proj['status']=='completed' and [list(row) for row in repeat['marks']]==proj['marks'];assert all(y>0 and y*y==prod(1+x*s for s in abc) for x,y in proj['marks'])
            record=dict(abc=abc,rank=r,kummer_lower=rank,kummer_words=words,exponent=ex,norm_candidates=proj['norms'],marks=proj['marks']);print(json.dumps(record,separators=(',',':')),file=dest,flush=True)
if __name__=='__main__':
 import sys
 main(*map(int,sys.argv[1:]))
