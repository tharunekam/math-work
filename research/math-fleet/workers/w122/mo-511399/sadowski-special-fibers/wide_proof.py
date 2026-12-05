"""Verify and compactly record unbounded integral-input proofs on prescribed-input curves."""
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
import json,sys,time,os
from flint import fmpz_mat,ctx
from check_archimedean_9932 import angles_and_period,verify_lattice
from census_height import verified_model
from segments import rows
from certify_prescribed import lower_rank
import fast_project,pell_fibers,w10_follow
root=Path(__file__).resolve().parent

def lattice(angles,stage,height):
    rank=len(angles)
    for extra in range(0,76,5):
        scale=stage+extra;C=10**scale;weights=[]
        for a in angles:
            w=(C*a).floor().unique_fmpz();assert w is not None;weights.append(int(w))
        B=fmpz_mat([[int(i==j) for j in range(rank)]+[weights[i]] for i in range(rank)]+[[0]*rank+[C]])
        L,T=B.lll(transform=True);assert L==T*B
        run=dict(scaleDigits=scale,heightDigits=height,weights=[str(w) for w in weights],matrix=[[str(T[i,j]) for j in range(rank+1)] for i in range(rank+1)])
        try:verify_lattice(run,angles)
        except AssertionError:continue
        return run
    raise ValueError('exact lattice bound remained too short')

def proof(row):
    abc=row['abc'];r=row['upper'];assert r==row['lower']==len(row['reduced'])
    if row['uniform_bounds_passed'] and 'extra_attempts' not in row:
        m=verified_model(row,7);index_power=13
    else:
        try:
            m=verified_model(row,7,10,150);index_power=14
        except AssertionError:
            m=verified_model(row,9,10,150,60);index_power=15
    p=index_power*r+3;h1,h2=p+102,p+(3 if index_power==15 else 2);s1=(r+1)*h1+12;s2=(r+1)*h2+12
    ctx.prec=4*(s1+170);angles,period=angles_and_period(abc,m['points']);assert period*10**8>1
    first=lattice(angles,s1,h1);second=lattice(angles,s2,h2);cuts=[2*(p+8+a['scaleDigits']-a['heightDigits']) for a in [first,second]];assert cuts[0]<(8000 if index_power==15 else 4000)
    bound=10**cuts[1];w10_follow.records=fast_project.fast_records;scan=w10_follow.search(abc,bound,10**8);assert scan['status']=='completed'
    use_native=os.environ.get('WIDE_NATIVE_NORMS')=='1' and (root/'norm_streams').is_file() and w10_follow.plan(abc)[0]*cuts[1]>30000
    if use_native:
        from native_records import records as native_records
        w10_follow.records=native_records
    else:w10_follow.records=pell_fibers.records
    ind=w10_follow.search(abc,bound,10**8)
    assert ind['status']=='completed' and ind['marks']==scan['marks'] and ind['norms']==scan['norms']
    assert all(x>0 and y*y==prod(1+a*x for a in abc) for x,y in scan['marks'])
    k,words=lower_rank(abc,m['points'],m['delta_factors']);raw=json.dumps([first,second],separators=(',',':')).encode()
    return dict(abc=abc,rank=r,kummer=k,good_primes=m['good_primes'],height_factor=index_power,scale=[first['scaleDigits'],second['scaleDigits']],cuts=cuts,lattice_sha256=sha256(raw).hexdigest(),norms=scan['norms'],marks=scan['marks'])

def run(shard,parts,limit,tag):
    src=root/f'wide-ranks-{shard}-of-{parts}.jsonl';dst=root/f'wide-proof-{tag}-{shard}.jsonl';done=set()
    done={tuple(z['abc']) for z in rows(dst) if 'error' not in z}
    fixes={tuple(r['abc']):r for f in root.glob('wide-recovery-*.jsonl') for r in map(json.loads,f.read_text().splitlines()) if r['uniform_bounds_passed']}
    with dst.open('a',buffering=1) as out:
        for i,r in enumerate(rows(src)):
            if i>=limit:break
            abc=tuple(r['abc']);r=fixes.get(abc,r)
            if abc in done or r.get('upper')!=len(r.get('reduced',[])):continue
            try:z=proof(r)
            except (AssertionError,ValueError,ArithmeticError) as e:
                import traceback
                z=dict(abc=abc,error=str(e),line=traceback.extract_tb(e.__traceback__)[-1].lineno,location=Path(traceback.extract_tb(e.__traceback__)[-1].filename).name)
            print(json.dumps(z,default=int,separators=(',',':')),file=out,flush=True)
            if len(z.get('marks',[]))>=5:print('HIGH',abc,z['marks'],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
