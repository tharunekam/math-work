"""Compile the isolated conditional lemma under the fleet runtime lock. No staging or builds."""
from datetime import datetime,timezone
import hashlib,json,os,signal,subprocess,time,resource
from pathlib import Path
p=Path(__file__).resolve().parent
root='/workspace/scratch/993f2fea07fd/lean-env'
lock='/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh'
src=p/'ChunkedEightAudit.lean'
utc=lambda:datetime.now(timezone.utc).isoformat()
inner='set -eu; source "$1/env.sh"; export TMPDIR="$2/tmp"; cd "$OMA_FC"; exec lake env lean -j 1 -M 6144 -s 32768 "$3"'
args=['bash',lock,'exclusive',root,'--','timeout','--kill-after=10s','1800s','bash','-c',inner,'bash',root,str(p),str(src)]
sha=hashlib.sha256(src.read_bytes()).hexdigest()
def rss_tree(rootpid):
    parent={};rss={}
    for f in Path('/proc').glob('[0-9]*/stat'):
        try:
            a=f.read_text().rsplit(') ',1)[1].split(); q=int(f.parent.name);parent[q]=int(a[1]);rss[q]=int(a[21])*os.sysconf('SC_PAGE_SIZE')//1024
        except (OSError,IndexError,ValueError):continue
    ids={rootpid}
    while True:
        more={q for q,k in parent.items() if k in ids}-ids
        if not more:break
        ids.update(more)
    return sum(rss.get(q,0) for q in ids), ids
meta={'source_sha256':sha,'source_bytes':src.stat().st_size,'theorem':'GreenHitting.eight_excluded','status':'running','official_H4_check':False,'wall_limit_seconds':1800,'rss_limit_KiB':7*1024*1024,'command':args,'started_at':utc(),'log':'full.log'}
def save(name,obj):
 f=p/name;tmp=p/(name+'.tmp');tmp.write_text(json.dumps(obj,indent=2)+'\n');tmp.replace(f)
save('full-receipt.json',meta)
with (p/'full.log').open('wb') as out:
    t=time.monotonic(); proc=subprocess.Popen(args,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
    peak=0
    while proc.poll() is None:
        rss, ids=rss_tree(proc.pid);peak=max(peak,rss)
        if rss>meta['rss_limit_KiB']:
            for pid in sorted(ids,reverse=True):
                try:os.kill(pid,signal.SIGKILL)
                except ProcessLookupError:pass
            meta['terminated_by']='aggregate RSS exceeded limit';break
        save('full-progress.json',{'time':utc(),'elapsed_seconds':round(time.monotonic()-t,1),'rssKiB':rss,'peak_sampled_rssKiB':peak})
        time.sleep(2)
    rc=proc.wait()
meta.update({'status':'finished','exit':rc,'end':utc(),'elapsed_seconds':round(time.monotonic()-t,2),'peak_sampled_aggregate_rss_KiB':peak,'peak_process_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'log_sha256':hashlib.sha256((p/'full.log').read_bytes()).hexdigest()})
save('full-receipt.json',meta);print(json.dumps(meta));raise SystemExit(rc)
