"""Run one exclusive coefficient frontier, retaining exact ordinary hits before chart progress."""
import argparse,hashlib,json,os,subprocess,time
from math import isqrt,prod
from pathlib import Path
HERE=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(path,row):
    temp=path.with_suffix('.partial')
    with temp.open('w') as f:
        json.dump(row,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    temp.replace(path)
def accepted(abc,marks):
    out=[]
    for x in marks:
        n=prod(1+k*x for k in abc);y=isqrt(n)
        if y*y==n:out.append([x,y])
    return out
def run(a):
    d=json.loads((HERE/'input.json').read_text());row=d['rows'][a.row]
    lower,upper=a.lower,a.upper;lo=a.start if a.start is not None else lower+1;hi=a.stop if a.stop is not None else upper
    assert 1<=lower<upper<=10_000_000 and lower<lo<=hi<=upper and 0<a.chunk<=upper
    out=a.out;out.mkdir(parents=True,exist_ok=True)
    if any(out.iterdir()):raise ValueError('choose an empty result directory')
    extra=set() if a.dense_only else set(d['shared_sparse_pool'])
    old=lambda v:1<=v<=lower or v in extra
    valid=lambda v:1<=v<=upper or v in extra
    assert all(valid(v) for v in range(lower,upper+1,upper-lower))
    marks=row['marks'];all_x=sorted(marks+row['additional']);positive=accepted(row['abc'],marks)
    assert {x for x,y in positive}==set(marks)
    pins={}
    for line in (HERE/'SOURCE.sha256').read_text().splitlines():
        value,name=line.split('  ');assert digest(HERE/name)==value;pins[name]=value
    request=dict(row=a.row,lower=lower,upper=upper,start=lo,stop=hi,chunk=a.chunk,sparse_only_outside_dense=sorted(v for v in extra if v>upper),
                 old_sparse_exemptions_within_frontier=sorted(v for v in extra if lower<v<=upper),dense_only=a.dense_only,
                 source_sha256=pins,checkout=os.getenv('GITHUB_SHA'),original_positive_control=dict(abc=row['abc'],squares=positive,
                 all_slopes_in_previous_pool=all(old(k) for k in row['abc']),control_outside_dense=any(k>upper for k in row['abc'])))
    dump(out/'request.json',request)
    progress=dict(status='incomplete',row=a.row,verified_through=lo-1,first_remaining=lo,last_requested=hi,completed_chunks=0,
                  distinguished_slopes=0,partner_joins=0,signature_candidates=0,unrestricted_pivots=0,
                  new_four_models=[],six_candidates=[],elapsed_seconds=0)
    dump(out/'progress.json',progress)
    start=time.monotonic();counts=0;current_hits=[];seen=set()
    message=' '.join(map(str,[lower,upper,lo,hi,a.chunk,*marks[:4],*sorted(extra)]))+'\n'
    proc=subprocess.Popen([str(a.binary.resolve())],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write(message);proc.stdin.close()
    for line in proc.stdout:
        label,*fields=line.split();values=list(map(int,fields))
        if label=='setup':
            assert len(values)==2 and values==[upper+sum(v>upper for v in extra),upper-lower-sum(lower<v<=upper for v in extra)]
            progress['setup_seconds']=round(time.monotonic()-start,3);dump(out/'progress.json',progress);continue
        if label=='hit':
            i,*abc=values;assert abc==sorted(set(abc)) and len(abc)==3 and all(valid(v) for v in abc)
            assert lo<=i<=hi and i==min(v for v in abc if not old(v)) and tuple(abc) not in seen
            seen.add(tuple(abc));counts+=1
            found=accepted(abc,all_x)
            if all(x in {w[0] for w in found} for x in marks[:4]):
                result={'abc':abc,'ordinary_roots':found,'owner_slope':i}
                if len(found)>=6:
                    for x,y in found:assert y*y==prod(1+k*x for k in abc)
                    key=hashlib.sha256(repr((abc,found)).encode()).hexdigest()
                    dump(out/f'six-{key}.json',result);progress['six_candidates'].append(key)
                current_hits.append(result);dump(out/f'model-{abc[0]}-{abc[1]}-{abc[2]}.json',result)
            continue
        if label!='done' or len(values)!=6:raise ValueError(line)
        l,r,owners,partners,hits,free=values
        assert l==progress['verified_through']+1 and l<=r<=hi and hits==counts
        assert owners==r-l+1-sum(l<=v<=r for v in extra)
        progress.update(verified_through=r,first_remaining=r+1 if r<hi else None)
        progress['completed_chunks']+=1;progress['distinguished_slopes']+=owners
        progress['partner_joins']+=partners;progress['signature_candidates']+=hits
        progress['unrestricted_pivots']+=free;progress['new_four_models'].extend(current_hits)
        progress['elapsed_seconds']=round(time.monotonic()-start,3);dump(out/'progress.json',progress)
        counts=0;current_hits=[]
        print(f"row {a.row} verified frontier through {r}; {progress['partner_joins']} joins",flush=True)
    assert proc.wait()==0 and progress['verified_through']==hi and counts==0
    progress['status']='completed';progress['elapsed_seconds']=round(time.monotonic()-start,3)
    dump(out/'progress.json',progress)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--row',type=int,choices=range(12),required=True);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--binary',type=Path,required=True)
    ap.add_argument('--lower',type=int,default=1_000_000);ap.add_argument('--upper',type=int,default=5_000_000)
    ap.add_argument('--start',type=int);ap.add_argument('--stop',type=int)
    ap.add_argument('--chunk',type=int,default=100_000);ap.add_argument('--dense-only',action='store_true')
    run(ap.parse_args())
