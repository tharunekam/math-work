"""Measure the diagnostic frontend only in a real upstream-sized cgroup."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import time

from make_landmarks import create
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'serial-variant'))
import scoped_batch as batch


def prepare():
    receipt = create(batch.RESULTS)
    baseline_receipt=json.loads((HERE/'diagnostic-input.json').read_bytes())
    if receipt['instrumented_sha256']!=baseline_receipt['instrumented_sha256'] or receipt['instrumented_bytes']!=baseline_receipt['instrumented_bytes']:
        raise ValueError('Generated diagnostic differs from the pinned trace manifest')
    file = batch.RESULTS/'W40Instrumented.lean'
    baseline = batch.WS / batch.REQ['submission']
    if sha256(baseline.read_bytes()).hexdigest()!=receipt['original_sha256']:
        raise ValueError('Diagnostic baseline differs from the staged canonical proof')
    shutil.copyfile(file,batch.FC/file.name)
    if (batch.FC/'W40-landmarks.tsv').exists():
        raise ValueError('Landmarks file unexpectedly existed before the run')


def run():
    results,fc = batch.RESULTS,batch.FC
    req=json.loads((results/'diagnostic-input.json').read_bytes())
    labels=req['landmarks_by_original_line']
    name='w40-occurrence-landmarks.scope'
    group=Path('/sys/fs/cgroup/system.slice')/name
    elan=Path.home()/'.elan'
    cmd=['sudo','-n','systemd-run','--quiet','--scope','--unit='+name,'-p','MemoryMax=6G','-p','MemorySwapMax=0',
         '--uid='+str(os.getuid()),'--gid='+str(os.getgid()),'--','timeout','-k','30','1800',
         'bwrap','--unshare-all','--die-with-parent','--new-session','--clearenv','--ro-bind','/usr','/usr',
         '--symlink','usr/bin','/bin','--symlink','usr/sbin','/sbin','--symlink','usr/lib','/lib',
         '--symlink','usr/lib64','/lib64','--ro-bind','/etc','/etc','--proc','/proc','--dev','/dev','--tmpfs','/tmp',
         '--ro-bind',str(elan),str(elan),'--bind',str(fc),str(fc),'--ro-bind',str(fc/'.lake/packages'),str(fc/'.lake/packages'),
         '--setenv','HOME','/tmp','--setenv','PATH',str(elan/'bin')+':/usr/bin:/bin','--setenv','ELAN_HOME',str(elan),
         '--setenv','LANG','C.UTF-8','--chdir',str(fc),'lake','env','lean','--json','W40Instrumented.lean']
    landmarks=fc/'W40-landmarks.tsv'
    count=0
    peak=0
    last=None
    snapshot=None
    start=time.monotonic()
    def record_marks():
        nonlocal count
        if not landmarks.exists():
            return
        lines=landmarks.read_bytes().splitlines(keepends=True)
        for line in lines[count:]:
            if not line.endswith(b'\n'):
                break
            n,mono=line.decode().split()
            item={'original_line':int(n),'label':labels[n],'lean_monotonic_ms':int(mono),
                  'observed_utc':datetime.now(timezone.utc).isoformat(),'scope':snapshot}
            with (results/'landmark-events.jsonl').open('a') as stream:
                print(json.dumps(item),file=stream,flush=True)
            if count==0:
                batch.save('first-landmark.json',item)
            count+=1
    with (results/'diagnostic-lean.log').open('w') as log, (results/'diagnostic-scope.jsonl').open('w') as stream:
        proc=subprocess.Popen(cmd,cwd=fc,stdout=log,stderr=subprocess.STDOUT)
        last_sample=0
        while proc.poll() is None:
            try:
                if group.exists():
                    counts=batch.counters(group)
                    batch.assert_cap(counts)
                    peak=max(peak,int(counts['memory.peak']))
                    events=counts['memory.events']
                    if time.monotonic()-last_sample>=2 or events!=last:
                        snapshot={'utc':datetime.now(timezone.utc).isoformat(),'scope_path':str(group),'counters':counts,
                                  'processes':batch.lean_processes(group)}
                        print(json.dumps(snapshot),file=stream,flush=True)
                        last_sample=time.monotonic()
                        last=events
                record_marks()
            except (FileNotFoundError,ProcessLookupError):
                pass
            time.sleep(0.2)
    record_marks()
    if landmarks.exists():
        shutil.copyfile(landmarks,results/'W40-landmarks.tsv')
    state=subprocess.run(['systemctl','show',name,'-p','Result','-p','MemoryPeak','-p','MemorySwapPeak'],capture_output=True,text=True)
    kern=subprocess.run(['sudo','-n','journalctl','-k','-b','--no-pager','-o','short-iso'],capture_output=True,text=True)
    seen=[int(x.split()[0]) for x in landmarks.read_text().splitlines()] if landmarks.exists() else []
    remaining=[int(n) for n in labels if int(n) not in seen]
    report={'kind':'diagnostic frontend with explicit marker commands','official_verdict':False,'command':cmd,
            'baseline_sha256':req['original_sha256'],'diagnostic_sha256':req['instrumented_sha256'],
            'exit':proc.returncode,'elapsed_seconds':round(time.monotonic()-start,3),'observed_markers':count,
            'last_observed_original_line':seen[-1] if seen else None,'next_unobserved_original_line':remaining[0] if remaining else None,
            'peak_charged_bytes':peak,'memory_events':last,'systemd_stdout':state.stdout,'systemd_stderr':state.stderr,
            'kernel_journal_exit':kern.returncode,'scope_kernel_oom_lines':[l for l in kern.stdout.splitlines() if name in l and 'oom' in l.lower()]}
    batch.save('diagnostic-result.json',report)
    print(json.dumps(report),flush=True)
    if not peak or not count:
        raise SystemExit(2)
    raise SystemExit(proc.returncode)


if __name__=='__main__':
    {'prepare':prepare,'run':run}[sys.argv[1]]()
