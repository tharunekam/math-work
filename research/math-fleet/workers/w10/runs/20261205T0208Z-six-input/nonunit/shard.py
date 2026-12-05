"""Run and audit a general two-slope census and its exact Pell follow-up."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import argparse,gzip,json,subprocess,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'signature/prerequisites'))
from follow import search

def parse(raw,a,B,X,C,threshold,brute=False):
    rich={}; declared={}; total=regular=0
    for line in raw.splitlines():
        tag,*data=line.split(); b,n,*rest=map(int,data)
        assert a<b<=B
        if tag=='M':
            assert (b,n) not in rich and b<n<=C and len(rest)>=threshold and rest==sorted(set(rest))
            assert all(1<=x<=X and (v:=(1+a*x)*(1+b*x)*(1+n*x))==isqrt(v)**2 for x in rest)
            rich[b,n]=rest
        else:
            assert tag=='B' and b not in declared and len(rest)==2
            assert rest[0]==max(0,min(X,(C-a-b)//(a*b)))
            regular+=rest[0];total+=rest[0]+n;declared[b]=rest[1]
    assert set(declared)==set(range(a+1,B+1))
    actual=Counter(b for b,c in rich)
    assert all(declared[b]==actual[b] for b in declared)
    if brute:
        direct={};inc=0
        for b in range(a+1,B+1):
            for c in range(b+1,C+1):
                marks=[]
                for x in range(1,X+1):
                    v=(1+a*x)*(1+b*x)*(1+c*x)
                    if isqrt(v)**2==v:marks.append(x)
                if len(marks)>=threshold:direct[b,c]=marks
                inc+=len(marks)
        assert inc==total and direct==rich
    return rich,dict(incidences=total,regular=regular,retained=len(rich))

def project(task):
    a,b,c,marks,X=task;r=search([a,b,c],10**100,1000000)
    if r['status']=='completed':
        assert [x for x,y in r['marks'] if x<=X]==marks
        assert all(prod(1+d*x for d in (a,b,c))==y*y for x,y in r['marks'])
    return r

def write_compressed(path,raw):
    data=gzip.compress(raw,mtime=0);path.write_bytes(data)
    return dict(file=path.name,raw_sha256=sha256(raw).hexdigest(),gzip_sha256=sha256(data).hexdigest())

def run(a,B,X,C,executable,out,workers):
    def census(B,X,C):
        return subprocess.check_output([str(executable),str(B),str(X),str(C),'3',str(a)])
    calibration=census(a+9,48,2500)
    _,check=parse(calibration.decode(),a,a+9,48,2500,3,True)
    raw=census(B,X,C)
    rich,s=parse(raw.decode(),a,B,X,C,3)
    sieve_art=write_compressed(out/f'a{a}-census.tsv.gz',raw)
    rows=[];hist=Counter();skips=[];five=[]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        tasks=((a,b,c,v,X) for (b,c),v in rich.items())
        for row in pool.map(project,tasks,chunksize=2):
            if row['status']=='completed':
                hist[len(row['marks'])]+=1
                if len(row['marks'])>=5:five.append(row)
                if len(row['marks'])>=6:print('SIX INPUTS',json.dumps(row),flush=True)
            else:skips.append(row['abc'])
            rows.append(json.dumps(row,separators=(',',':'))+'\n')
    assert sum(hist.values())+len(skips)==len(rich)
    proj_art=write_compressed(out/f'a{a}-projections.jsonl.gz',''.join(rows).encode())
    s.update(a=a,B=B,X=X,C=C,threshold=3,projection_bound='10^100',calibration=check,projection_histogram=dict(hist),skips=skips,five_or_more=five,census=sieve_art,projection=proj_art)
    (out/f'a{a}-summary.json').write_text(json.dumps(s,indent=2)+'\n')
    print('COMPLETED',a,s['incidences'],s['retained'],dict(hist),'skipped',len(skips),flush=True)
    return s

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('first','last','B','X','C'):p.add_argument(k,type=int)
    p.add_argument('executable',type=Path);p.add_argument('directory',type=Path);p.add_argument('--workers',type=int,default=2)
    t=p.parse_args();t.directory.mkdir(exist_ok=True,parents=True)
    for a in range(t.first,t.last+1):run(a,t.B,t.X,t.C,t.executable.resolve(),t.directory,t.workers)
