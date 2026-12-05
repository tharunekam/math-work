"""Replay a newly found two-cover point and close its integral-input classification."""
from itertools import combinations
from math import prod
from fractions import Fraction
from pathlib import Path
import json,sys
from sympy import factorint
from search_atlas import verify
from cover_classes import known_classes
from census_height import verified_model
from wide_proof import proof
from prescribed_rank import root

def close(idx):
    z=json.loads((root/f'wide-cover-found-{idx}.json').read_bytes());p=verify(z['chart'],*z['chart_point']);abc=z['abc'];pts=[str(prod(abc)*Fraction(v)) for v in p];assert pts==z['point']
    r=z['original_rank_record'].copy();r['reduced']=r['reduced']+[pts];S=[-1]+z['selmer']['primes'];words=known_classes(z['selmer']['roots'],S,r['reduced'])
    assert len(words)==1<<(len(r['reduced'])+2) and len(words)==z['independent_size_after']
    r['lower']=len(r['reduced']);assert r['lower']==r['upper'];assert r['upper']<=z['selmer']['upper']
    verified_model(r,9,10,150,60);r['uniform_bounds_passed']=True;r['extra_attempts']=[['quartic',idx,z['height'],z['chart_point']]]
    record=proof(r);assert record['rank']==record['kummer']==r['upper']
    (root/f'wide-recovery-cover-{idx}.jsonl').write_text(json.dumps(r,separators=(',',':'))+'\n')
    (root/f'wide-recovered-global-{idx}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print('CLOSED',idx,abc,r['upper'],record['cuts'],record['norms'],record['marks'],flush=True)

if __name__=='__main__':
    for i in map(int,sys.argv[1:]):close(i)
