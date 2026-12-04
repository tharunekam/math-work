"""Observe this worker's check scope without changing any quota, command or theorem."""
from pathlib import Path
import json, os, subprocess, time


def read(path):
    try: return path.read_text().strip()
    except OSError: return None


def systemd(*args):
    try:
        p=subprocess.run(['systemctl','show',*args],capture_output=True,text=True,timeout=3)
        return p.stdout.strip() if p.returncode==0 else ''
    except (OSError,subprocess.TimeoutExpired): return ''


def sample(cg):
    def counters(name):
        raw=read(cg/name)
        return dict((k,int(v)) for k,v in (line.split() for line in raw.splitlines())) if raw else {}
    ids=(read(cg/'cgroup.procs') or '').split(); names={}; phases=set(); max_threads=0; max_rss_kib=0
    for pid in ids:
        proc=Path('/proc')/pid
        name=read(proc/'comm')
        if not name:continue
        names[name]=1+names.get(name,0)
        try: args=(proc/'cmdline').read_bytes().split(b'\0')
        except OSError: args=[]
        if name=='lean' and b'--json' in args:phases.add('submitted Lean')
        elif name=='lean' and b'--run' in args:phases.add('module staging')
        elif name=='lake' and b'build' in args:phases.add('prerequisite build')
        status=read(proc/'status') or ''
        for line in status.splitlines():
            if line.startswith('Threads:'):max_threads=max(max_threads,int(line.split()[1]))
            elif line.startswith('VmRSS:'):max_rss_kib=max(max_rss_kib,int(line.split()[1]))
    return dict(phase=sorted(phases),processes=names,largest_process_threads=max_threads,largest_process_rss_kib=max_rss_kib,
                memory_current=read(cg/'memory.current'),memory_peak=read(cg/'memory.peak'),memory_max=read(cg/'memory.max'),
                memory_events=counters('memory.events'),pids_current=read(cg/'pids.current'),pids_max=read(cg/'pids.max'),pids_events=counters('pids.events'))


def wait_check(proc, timeout, results, label, unit, start):
    deadline=start+timeout
    path=None; prev_phase=None
    with (results/(label+'.resources.jsonl')).open('w') as out:
        while proc.poll() is None:
            if time.monotonic()>=deadline:raise subprocess.TimeoutExpired(proc.args,timeout)
            if path is None and unit:
                c=systemd('--property=ControlGroup','--value',unit)
                if c.startswith('/') and '..' not in Path(c).parts:
                    path=Path('/sys/fs/cgroup')/c.lstrip('/')
            if path and path.is_dir():
                try: s=sample(path)
                except (OSError,ValueError) as error:s={'phase':[],'sample_error':str(error)}
                s['elapsed_seconds']=round(time.monotonic()-start,3);out.write(json.dumps(s,separators=(',',':'))+'\n');out.flush()
                if s['phase'] and s['phase']!=prev_phase:
                    print('W20_CHECK_PHASE '+str(s['phase'])+' at '+str(s['elapsed_seconds'])+'s',flush=True);prev_phase=s['phase']
            try:return proc.wait(timeout=max(.05,min(3.0,deadline-time.monotonic())))
            except subprocess.TimeoutExpired:pass
    return proc.returncode
