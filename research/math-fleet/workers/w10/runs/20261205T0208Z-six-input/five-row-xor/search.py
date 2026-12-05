"""Exact integer acceptance streamed from a finite three-slope signature join."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
import json,subprocess,tempfile,time

HERE=Path(__file__).resolve().parent

def root(abc,x):
    value=prod(a*x+1 for a in abc);y=isqrt(value)
    return y if y*y==value else None

def atomic(path,row):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(row,sort_keys=True,indent=2)+'\n')
    tmp.replace(path)

def process(binary,spec,index,cap,out,with_extra):
    started=time.monotonic();row=spec['rows'][index];marks=row['marks'];all_x=sorted(set(marks+row['additional']))
    pool=spec['shared_sparse_pool'] if with_extra else []
    text=' '.join(map(str,[cap,*marks[:4],*pool]))+'\n'
    rows=[];discovery=[];fingerprints=0
    with tempfile.TemporaryFile(mode='w+') as stderr:
        proc=subprocess.Popen([str(binary)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=stderr,text=True)
        proc.stdin.write(text);proc.stdin.close()
        for line in proc.stdout:
            abc=list(map(int,line.split()));assert len(abc)==3 and abc==sorted(set(abc))
            assert all(0<a<=cap or a in pool for a in abc);fingerprints+=1
            if not all(root(abc,x) is not None for x in marks[:4]):continue
            ordinates=[[x,y] for x in all_x if (y:=root(abc,x)) is not None]
            if len(ordinates)>=6:
                record=dict(abc=abc,roots=ordinates,source_original=row['abc'],source_index=index)
                for x,y in ordinates:assert y*y==prod(a*x+1 for a in abc)
                digest=sha256(repr((abc,ordinates)).encode()).hexdigest()
                atomic(out/('six-'+digest+'.json'),record);discovery.append(digest)
            rows.append(dict(abc=abc,roots=ordinates))
        assert proc.wait()==0
        stderr.seek(0);metrics={k:int(v) for k,v in (t.split('=') for t in stderr.read().strip().split())}
    assert metrics['fingerprint_candidates']==fingerprints
    assert len({tuple(r['abc']) for r in rows})==len(rows)
    if all(a<=cap or a in pool for a in row['abc']):
        original=next(e for e in rows if e['abc']==row['abc'])
        assert all(root(row['abc'],x)==y for x,y in original['roots'])
        assert set(marks)<={x for x,y in original['roots']}
    result=dict(index=index,checked_smallest_four=marks[:4],all_tested=all_x,original=row['abc'],
                bound=cap,with_extra=with_extra,metrics=metrics,models=sorted(rows,key=lambda x:x['abc']),
                six_files=discovery,elapsed_seconds=round(time.monotonic()-started,3),status='completed',
                source_sha256={p:sha256((HERE/p).read_bytes()).hexdigest() for p in ['input.json','join.cpp','search.py']})
    atomic(out/f'row-{index:02}.json',result)
    print(index,row['abc'],metrics,len(rows),max((len(z['roots']) for z in rows),default=0),result['elapsed_seconds'],flush=True)
    return result

if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('--binary',type=Path,required=True);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--indices',type=int,nargs='+',default=list(range(12)));ap.add_argument('--upper',type=int)
    ap.add_argument('--no-extra',action='store_true');a=ap.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    spec=json.loads((HERE/'input.json').read_text())
    for i in a.indices:
        process(a.binary.resolve(),spec,i,a.upper or spec['upper'],a.out,not a.no_extra)
