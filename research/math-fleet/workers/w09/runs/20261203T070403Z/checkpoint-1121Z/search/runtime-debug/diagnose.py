#!/usr/bin/env python3
import argparse,datetime,json,os,signal,subprocess,time
from pathlib import Path

p=argparse.ArgumentParser();p.add_argument('file');p.add_argument('--timeout',type=int,default=100)
p.add_argument('--threads',type=int,default=1);p.add_argument('--name',required=True)
p.add_argument('--strace',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent
runtime=here.parents[2]/'lean-runtime'
# This location is /workspace/.../mo121687/search/runtime-debug, so ascend to
# the workspace root explicitly to avoid accidentally selecting another run.
runtime=Path('/workspace/scratch/2e5e7e862e5e/lean-runtime')
formal=runtime/'formal'
manifest=json.loads((formal/'lake-manifest.json').read_text())
paths=[str(formal/'.lake/packages'/x['name']/'.lake/build/lib/lean') for x in manifest['packages']]
paths.append(str(formal/'.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=':'.join(paths))
command=[str(runtime/'run')]
if a.strace:command+=['strace','-f','-c','-o',str(here/(a.name+'.strace-summary'))]
command+=['lean','--profile',f'-j{a.threads}',str(Path(a.file).resolve())]
started=time.monotonic();snapshots=[]
with (here/(a.name+'.stdout')).open('w') as out,(here/(a.name+'.stderr')).open('w') as err:
    proc=subprocess.Popen(command,cwd=formal,env=env,stdout=out,stderr=err,start_new_session=True)
    print(json.dumps({'event':'start','name':a.name,'pid':proc.pid,'command':command}),flush=True)
    while proc.poll() is None and time.monotonic()-started<a.timeout:
        time.sleep(5)
        row={'elapsed':round(time.monotonic()-started,2),'pid':proc.pid}
        try:
            stat=Path(f'/proc/{proc.pid}/stat').read_text().split()
            row.update(comm=stat[1],state=stat[2],utime_ticks=int(stat[13]),stime_ticks=int(stat[14]),rss_pages=int(stat[23]))
            allstats={}
            for entry in Path('/proc').iterdir():
                if entry.name.isdigit():
                    try:allstats[int(entry.name)]=(entry/'stat').read_text().split()
                    except (FileNotFoundError,PermissionError,ProcessLookupError):pass
            descendants=[]
            pending=[pid for pid,st in allstats.items() if int(st[3])==proc.pid]
            while pending:
                pid=pending.pop()
                try:
                    st=allstats[pid]
                    descendants.append({'pid':pid,'comm':st[1],'state':st[2],
                       'utime_ticks':int(st[13]),'stime_ticks':int(st[14]),'rss_pages':int(st[23])})
                    pending += [child for child,st in allstats.items() if int(st[3])==pid]
                except (FileNotFoundError,ProcessLookupError):pass
            row['descendants']=descendants
        except (FileNotFoundError,ProcessLookupError):pass
        snapshots.append(row)
        (here/(a.name+'.progress.json')).write_text(json.dumps(snapshots,indent=2)+'\n')
        if len(snapshots)%3==0:print(json.dumps(row),flush=True)
    timed_out=proc.poll() is None
    if timed_out:
        os.killpg(proc.pid,signal.SIGTERM)
        try:proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid,signal.SIGKILL);proc.wait()
    result={'name':a.name,'command':command,'lean_path':env['LEAN_PATH'],
       'exit_code':proc.returncode,'timed_out':timed_out,'elapsed':round(time.monotonic()-started,2),
       'finished_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
    (here/(a.name+'.result.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
    print((here/(a.name+'.stdout')).read_text(),flush=True)
    print((here/(a.name+'.stderr')).read_text(),flush=True)
