"""Determine sharp right-hand populations for every dense 33-site subinterval of a 21-point half."""
from pathlib import Path
import collections,hashlib,json,subprocess,sys,time,shutil

root=Path(__file__).resolve().parent
ranks=root.parent/'build'/'small.bin'
def read(path, separator):
    data={}
    for line in path.read_text().splitlines():
        w,k,c=line.split(separator)
        w,k=int(w),int(k)
        assert w not in data
        data[w]=(k,c)
    return data
def merge(d,new):
    for w,r in new.items():
        if w in d:
            assert d[w][0]==r[0]
        else:
            d[w]=r
def atomic_write(destination, data):
    temporary = destination.with_suffix(destination.suffix+'.pending')
    while True:
        try:
            if shutil.disk_usage(destination.parent).free < len(data)+1024*1024:
                time.sleep(5)
                continue
            with temporary.open('wb') as out:
                out.write(data)
                out.flush()
            if temporary.stat().st_size != len(data):
                raise OSError('incomplete output')
            temporary.replace(destination)
            return
        except OSError as e:
            if e.errno != 28:
                raise
            temporary.unlink(missing_ok=True)
            time.sleep(5)
def run(name,args,input_data,destination):
    command=[str(root/name),*map(str,args)]
    requests = {int(s.split()[0]):s for s in input_data.splitlines()}
    rows = {}
    if destination.exists():
        for chunk in destination.read_bytes().splitlines(keepends=True):
            if not chunk.endswith(b'\n'):
                continue
            fields=chunk.split()
            if len(fields)!=3:
                continue
            w=int(fields[0])
            assert w in requests and w not in rows
            rows[w]=chunk
    missing=[w for w in sorted(requests) if w not in rows]
    for start in range(0,len(missing),256):
        batch=missing[start:start+256]
        result=subprocess.run(command,input=('\n'.join(requests[w] for w in batch)+'\n').encode(),
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
        complete=result.stdout.splitlines(keepends=True)
        assert len(complete)==len(batch)
        for w,line in zip(batch,complete,strict=True):
            assert line.endswith(b'\n') and len(line.split())==3 and int(line.split()[0])==w
            rows[w]=line
        atomic_write(destination,b''.join(rows[w] for w in sorted(rows)))
    assert set(rows)==set(requests)
    return dict(command=command,exit_status=0,output=destination.name)
def main():
    start=time.monotonic()
    designs=(root/'all-placements.tsv').read_bytes()
    assert designs==(root/'all-placements-census.tsv').read_bytes()
    assert hashlib.sha256(designs).hexdigest()=='3f9de55038cfb3b018d8587221f0b88fcb3dbc16a508326dd33b4fe7231e628a'
    placement={int(w):int(m) for w,m in (s.split() for s in designs.decode().splitlines())}
    assert len(placement)==7438
    witnesses=read(root/'front3-maxima.tsv',' ')
    merge(witnesses,read(root/'rank_witness-tight.tsv',' '))
    uppers=read(root/'front3-exact.tsv','\t')
    merge(uppers,read(root/'rank_geometry-tight.tsv','\t'))
    assert witnesses.keys()==uppers.keys() and witnesses.keys()<=placement.keys()
    todo=sorted(placement.keys()-witnesses.keys())
    print('reused',len(witnesses),'new',len(todo),flush=True)
    records=[]
    p=root/'placement-new-maxima.tsv'
    records.append(run('rank_maximum',[ranks,'--maximum'],''.join(f'{w} 45\n' for w in todo),p))
    extra=read(p,' ')
    assert extra.keys()==set(todo)
    merge(witnesses,extra)
    q=root/'placement-new-certificates.tsv'
    records.append(run('rank_geometry',[ranks],''.join(f'{w} {extra[w][0]}\n' for w in todo),q))
    merge(uppers,read(q,'\t'))
    assert witnesses.keys()==uppers.keys()==placement.keys()
    hist=collections.Counter()
    placement_hist=[collections.Counter() for _ in range(13)]
    cumulative=[collections.Counter() for _ in range(13)]
    for w,(k,s) in witnesses.items():
        right=int(s)
        board=w|(right<<45)
        assert 0<=w<1<<45 and w.bit_count()==21 and 0<=right<1<<45 and right.bit_count()==k==uppers[w][0]
        assert all(not (board&(board>>d)&(board>>(2*d))&(board>>(3*d))) for d in range(1,30))
        expected=sum(1<<a for a in range(13) if ((w>>a)&((1<<33)-1)).bit_count()>=18)
        assert placement[w]==expected
        hist[k]+=1
        for a in range(13):
            if expected>>a&1:placement_hist[a][k]+=1
            if expected>>a:cumulative[a][k]+=1
    def save(name,rec,sep):
        atomic_write(root/name,''.join(f'{w}{sep}{rec[w][0]}{sep}{rec[w][1]}\n' for w in sorted(rec)).encode())
    save('placement-maxima.tsv',witnesses,' ')
    save('placement-certificates.tsv',uppers,'\t')
    cmd=[str(root/'check_gap'),str(ranks),str(root/'placement-certificates.tsv')]
    verify=subprocess.run(cmd,check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert 'cases 7438 nodes' in verify.stdout and 'leaves' in verify.stdout
    result=dict(scope='Exhaustive finite replays and matching physical witnesses. Universal Lean proof pending.',
        population=21,dense_window_length=33,dense_window_threshold=18,positions=13,
        original_population=8281508,profiles=len(witnesses),additional_profiles=len(todo),
        maximum_total=21+max(hist),maximum_right_histogram=dict(sorted(hist.items())),
        windows_by_start=placement_hist,cumulative_windows_by_minimum_start=cumulative,
        attaining_left_halves=sorted(w for w,v in witnesses.items() if v[0]==max(hist)),
        generation=records,final_checker=dict(command=cmd,stdout=verify.stdout,exit_status=verify.returncode),
        sha256={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in
        ['18.tsv','19.tsv','all-placements.tsv','placement-maxima.tsv','placement-certificates.tsv']},
        elapsed_seconds=round(time.monotonic()-start,2))
    (root/'placement-exact.json').write_text(json.dumps(result,indent=2)+'\n')
    print('right population counts',sorted(hist.items()),'maximum',result['maximum_total'],verify.stdout,flush=True)
if __name__=='__main__':
    main()
