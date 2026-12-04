"""Measure a fresh frozen-source compile from the independent review directory."""
import hashlib, json, os, pathlib, subprocess, time
p=pathlib.Path(__file__).resolve().parent
src=p/'BinarySpokeProfiles.lean'
r=pathlib.Path('/workspace/scratch/993f2fea07fd/lean-env')
fc=r/'formal-conjectures'
paths=[fc/'.lake/build/lib/lean',*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ,LEAN_PATH=':'.join(map(str,paths)))
cmd=['bash',str(r.parent/'resume-20261203T2156Z/tools/runtime_lock.sh'),'shared',str(r),'--','timeout','450',str(r/'lean-4.33.1-linux/bin/lean'),'-j1','-DwarningAsError=true',str(src)]
start=time.monotonic(); proc=subprocess.Popen(cmd,cwd=p.parent/'review',env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
observations=[]
while proc.poll() is None:
    try:
        out,err=proc.communicate(timeout=15)
    except subprocess.TimeoutExpired:
        elapsed=round(time.monotonic()-start,1)
        ps=subprocess.check_output(['ps','-eo','pid,ppid,etimes,pcpu,rss,stat,wchan:25,comm'],text=True)
        msg={'seconds':elapsed,'threads':[line for line in ps.splitlines() if any(line.endswith(' '+c) for c in ['lean','flock','timeout'])]}
        for line in msg['threads']:
            if line.endswith(' lean'):
                pid=line.strip().split()[0]
                try:msg['io']=(pathlib.Path('/proc')/pid/'io').read_text()
                except OSError:pass
        observations.append(msg); print(json.dumps(msg),flush=True)
        continue
    break
out,err=proc.communicate(); elapsed=time.monotonic()-start
result={'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'command':cmd,'cwd':str(p.parent/'review'),'exit_code':proc.returncode,'seconds':elapsed,'lean_path':list(map(str,paths)), 'stdout':out,'stderr':err,'observations':observations}
(p/'diagnosed_replay.json').write_text(json.dumps(result,indent=2)+'\n'); print(json.dumps({'exit':proc.returncode,'seconds':elapsed,'stdout':out,'stderr':err}),flush=True)
