"""Partition and supervise the exact conic searches. The child performs one vector at a time."""
import argparse,gzip,hashlib,json,os,signal,subprocess,sys,time
from collections import Counter
from pathlib import Path

HERE=Path(__file__).resolve().parent
VERIFIED={'verified_finite_chart','known_polynomial_section','constant_no_positive_new_mark','identically_infinity'}


def dump(p,v):
    t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(v,indent=2)+'\n');t.replace(p)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def vecs(level):
    out=sorted((m,n,k) for k in range(1,level+1) for m in range(1-level,level)
               for n in range(1-level,level) if abs(m)+abs(n)+k==level)
    assert len(out)==1+2*level*(level-1)
    return out
def label(index,slot):return f'{index}:{slot}'
def path(out,index,slot):return out/'charts'/f'{index:03}-{slot}.json.gz'


def summarize(out,reason,fail=None):
    q=json.loads((out/'request.json').read_text());done=[];remaining=[];statuses=Counter();bounds=[]
    for i,j in q['target_charts']:
        file=path(out,i,j)
        if file.exists():
            v=json.loads(gzip.decompress(file.read_bytes()));s=v['status']
            assert v['index']==i and v['vector']==q['vectors'][i]+[j]
            statuses[s]+=1
            if s in VERIFIED:done.append(label(i,j))
            else:remaining.append(label(i,j))
            bounds.extend(int(z['cutoff']).bit_length() for z in v.get('replay',[]))
        else:statuses['missing']+=1;remaining.append(label(i,j))
    status='verified_selected_domain' if not remaining else 'incomplete'
    summary=dict(status=status,reason=reason,level=q['level'],part=q['part'],parts=q['parts'],
                 selected=len(q['target_charts']),verified_chart_ids=done,remaining_chart_ids=remaining,
                 statuses=dict(statuses),candidate_files=sorted(p.name for p in (out/'candidates').glob('*.json')),
                 highest_replay_cutoff_bits=max(bounds,default=0),worker_events=fail or [])
    dump(out/'summary.json',summary)
    tmp=out/'retry.txt.tmp';tmp.write_text(''.join(s+'\n' for s in remaining));tmp.replace(out/'retry.txt')
    return summary


def worker(out,level,i,slots):
    import charts as core
    vec=vecs(level)[i];assert tuple(vec)==core.vectors(level)[i]
    # Persist numerical observations on ALL requested slots before symbolic processing begins.
    for j in slots:
        rec={'vector':list(vec)+[j]};tests=0;ints=[];poles=[]
        for tt,sy in core.p.pell(100831):
            for ss in (sy,-sy):
                x=core.ordinary(tt,ss,*vec,j);tests+=1
                if x is None:poles.append([tt,ss])
                elif x.denominator==1:ints.append(core.hit(out,rec,tt,ss,x.numerator))
        dump(out/'checkpoints'/f'{i:03}-{j}-early.json',dict(vector=rec['vector'],tests=tests,integral=ints,poles=poles))
    for j in slots:
        dump(out/'active.json',dict(index=i,slot=j,vector=vec,stage='symbolic_and_replay'))
        start=time.monotonic();rec=core.calculate(out,vec,i,j)
        rec['elapsed_seconds']=round(time.monotonic()-start,3)
        core.save(path(out,i,j),rec)
        summarize(out,'checkpoint_after_chart')
        print(label(i,j),rec['status'],rec['elapsed_seconds'],flush=True)


def args():
    p=argparse.ArgumentParser()
    p.add_argument('--level',type=int,choices=(5,6,7),required=True)
    p.add_argument('--part',type=int,default=0);p.add_argument('--parts',type=int,default=12)
    g=p.add_mutually_exclusive_group();g.add_argument('--only');g.add_argument('--only-file',type=Path)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--vector-seconds',type=int,default=420);p.add_argument('--shard-seconds',type=int,default=2100)
    p.add_argument('--worker-index',type=int,help=argparse.SUPPRESS)
    return p.parse_args()


def main():
    a=args();out=a.out.resolve();level=a.level
    if a.worker_index is not None:
        worker(out,level,a.worker_index,[int(z) for z in a.only.split(',')]);return
    if not 0<=a.part<a.parts<=200 or a.vector_seconds<=0 or a.shard_seconds<=0:raise ValueError('invalid bounds')
    if level==5 and not (a.only or a.only_file):raise ValueError('level 5 is restricted to explicit controls')
    out.mkdir(parents=True,exist_ok=True)
    if any(out.iterdir()):raise ValueError('choose an empty output directory')
    for folder in ['charts','candidates','checkpoints']:(out/folder).mkdir()
    hashes={}
    for l in (HERE/'SOURCE.sha256').read_text().splitlines():
        h,n=l.split('  ');assert digest(HERE/n)==h;hashes[n]=h
    import sympy
    assert sympy.__version__=='1.14.0'
    vectors=vecs(level)
    eligible={(i,j) for i in range(len(vectors)) if i%a.parts==a.part for j in range(4)}
    targets=eligible
    if a.only or a.only_file:
        tokens=a.only.split(',') if a.only is not None else a.only_file.read_text().split()
        requested=set()
        for z in tokens:
            i,*slots=map(int,z.split(':'))
            if len(slots)>1:raise ValueError(f'invalid selector {z}')
            requested.update((i,j) for j in (slots or range(4)))
        if not requested<=eligible:raise ValueError('selected chart outside this shard')
        targets=requested
    dump(out/'request.json',dict(level=level,part=a.part,parts=a.parts,all_level_vectors=len(vectors),vectors=vectors,
          target_charts=sorted(targets),source_sha256=hashes,checkout=os.environ.get('GITHUB_SHA'),
          vector_seconds=a.vector_seconds,shard_seconds=a.shard_seconds))
    events=[];terminated=False;proc=None;deadline=time.monotonic()+a.shard_seconds
    def stop(signum,frame):
        nonlocal terminated
        terminated=True
        if proc is not None:proc.terminate()
    signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
    s=summarize(out,'starting')
    for i in sorted({v[0] for v in targets}):
        left=deadline-time.monotonic()
        if terminated or left<=1:break
        slots=sorted(j for vi,j in targets if vi==i)
        cmd=[sys.executable,'-B',str(Path(__file__).resolve()),'--level',str(level),'--worker-index',str(i),
             '--only',','.join(map(str,slots)),'--out',str(out)]
        proc=subprocess.Popen(cmd)
        try:
            ret=proc.wait(timeout=min(a.vector_seconds,left))
            if ret:events.append(dict(index=i,status='child_exit',exit_code=ret))
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:proc.wait(timeout=3)
            except subprocess.TimeoutExpired:proc.kill();proc.wait()
            events.append(dict(index=i,status='vector_or_shard_time_limit'))
        finally:proc=None
        s=summarize(out,'checkpoint_after_vector',events)
    s=summarize(out,'interrupted' if terminated else 'wall_limit' if time.monotonic()>=deadline else 'finished_requested_vectors',events)
    files=sorted(f for f in out.rglob('*') if f.is_file() and not f.name.endswith(('.partial','.tmp')) and f.name!='SHA256SUMS')
    (out/'SHA256SUMS').write_text(''.join(digest(f)+'  '+str(f.relative_to(out))+'\n' for f in files))
    print(json.dumps(dict(status=s['status'],verified=len(s['verified_chart_ids']),remaining=len(s['remaining_chart_ids']),
                          candidates=len(s['candidate_files']),manifest=digest(out/'SHA256SUMS'))),flush=True)
    if s['remaining_chart_ids']:sys.exit(3)

if __name__=='__main__':main()
