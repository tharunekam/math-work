import gzip,json,math,sys
from pathlib import Path
from flint import ctx
from check_archimedean_9932 import angles_and_period,verify_lattice
import pell_fibers,w10_follow
from dual_expanded_height import checked

def verify(r):
    model=checked(r['rank']);abc=model['abc'];rnk=model['rank'];ledger=r['lattice'];scan=r['projection']
    assert ledger['abc']==scan['abc']==abc and ledger['rank']==rnk
    first,second=ledger['runs'];power=13*rnk+3
    assert [first['heightDigits'],second['heightDigits']]==[power+102,power+2]
    ctx.prec=(first['scaleDigits']+100)*4
    angles,period=angles_and_period(abc,model['points']);assert period*10**8>1
    for run in (first,second):verify_lattice(run,angles)
    cutoff=lambda t:2*(power+8+t['scaleDigits']-t['heightDigits'])
    assert cutoff(first)<4000
    h=cutoff(second);assert ledger['originalInputExponent']==scan['boundExponent']==h
    assert scan['status']=='completed'
    xs=scan['marks'];assert all(y*y==math.prod(1+a*x for a in abc) and 0<x<=10**h for x,y in xs)
    w10_follow.records=pell_fibers.records
    replay=w10_follow.search(abc,10**h,10**8)
    assert replay['status']=='completed' and [list(t)for t in replay['marks']]==xs
    return [abc,rnk,h,len(xs),scan['norms']]
if __name__=='__main__':
    if sys.argv[1]=='--pack':
        out=[]
        for p in sorted(Path('dual-genus-projections').glob('*.json.gz')):
            name=p.name.removesuffix('.json.gz')
            out.append(dict(rank=json.load(open('published-rank-'+name+'.json')),lattice=json.load(gzip.open(Path('dual-genus-lattices')/p.name,'rt')),projection=json.load(gzip.open(p,'rt'))))
        Path(sys.argv[2]).write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),compresslevel=8,mtime=0))
    else:
        for r in json.load(gzip.open(sys.argv[1],'rt')):print(json.dumps(verify(r),separators=(',',':')),flush=True)
