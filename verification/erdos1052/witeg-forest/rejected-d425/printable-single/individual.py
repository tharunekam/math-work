"""Close registered base witnesses directly from their small printable streams."""
from pathlib import Path
import fcntl,hashlib,json,os,resource,subprocess,sys,time
b=Path(__file__).resolve().parent;h=b.parent
mode='ordinary'
ws=[x['w'] for x in json.loads(Path(sys.argv[1]).read_text())]
raw=dict(ln.split('\t',1) for ln in (b/'encoded.tsv').read_text().splitlines())
lookup={x['w']:x for x in json.loads((h/'reference.json').read_bytes())['rows']}
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[b/'individual',b,h/'compressed',h/'core',h/'compact-agent/hot',h/'compact-agent',h/'fast-agent',h/'cover-agent/h3-build']))}
version=subprocess.check_output(['lean','--version'],text=True).strip()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def check(cwd,argv):
    with (b/'individual/stdout.tmp').open('w+b') as tmp:
        start=time.monotonic();proc=subprocess.Popen(argv,cwd=cwd,env=env,stdout=tmp,stderr=subprocess.STDOUT)
        _,s,usage=os.wait4(proc.pid,0);proc.returncode=os.waitstatus_to_exitcode(s)
        tmp.seek(0);out=tmp.read().decode()
    return dict(argv=argv,exit_code=proc.returncode,seconds=round(time.monotonic()-start,3),max_rss_KiB=usage.ru_maxrss,stdout_and_stderr=out)
def check_module(cwd,m,mem):
    ops=[]
    for cmd in [['lean','-j1','-s','65536','-M'+str(mem),'-DElab.async=false','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],['leanchecker','-v',m]]:
        v=check(cwd,cmd);ops.append(v)
        if v['exit_code']:break
    return ops
ops=check_module(b,'WitegGuardedStream',820)
if len(ops)!=2 or ops[-1]['exit_code']:raise RuntimeError(ops)
(b/'individual/common-receipt.json').write_text(json.dumps(ops,indent=2)+'\n')
for w in ws:
    row=lookup[w];assert row['group']==0
    term=f'WitegRow{w}.rejected';m=f'WitegRejectedRow{w}';d=b/'individual';f=d/(m+'.lean')
    stream=raw[str(w)]
    f.write_text(f"""import WitegGuardedStream
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000
namespace WitegRow{w}
open WitegForest
theorem accepted : WitegGuardedStream.test .ordinary {w} "{stream}" = true := by decide +kernel
theorem rejected : (searchMode {w} 53 .ordinary).unresolved = 0 := WitegGuardedStream.single _ _ _ accepted
#print axioms rejected
end WitegRow{w}
""")
    with (h.parent.parent/'verified-runtime/compact-light.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX);ops=check_module(d,m,1680)
    if len(ops)!=2 or ops[-1]['exit_code']:
        (d/(m+'-failed.json')).write_text(json.dumps(ops,indent=2)+'\n')
        print('defer',w,ops[-1]['stdout_and_stderr'][:140],flush=True);continue
    assert ops[0]['stdout_and_stderr']==f"'{term}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    local=h/'local-rows'/str(w);local.mkdir(exist_ok=True)
    archive=local/f'row-{w}-sources.tar.gz'
    args=[sys.executable,str(h/'compact-agent/pack_scalar.py'),m,term,str(archive)]
    for path in [d,b,h/'compressed',h/'compact-agent/hot',h/'cover-agent/h3-build']:args+=['--source-dir',str(path)]
    subprocess.run(args,check=True,stdout=subprocess.DEVNULL)
    rec=dict(session_id='sess-20261208-2219-d425',base=w,row=row,lean=version,theorem=term,source_archive=archive.name,
             archive_sha256=sha(archive),source_sha256=sha(f),stream_bytes=len(stream),nodes=row['visited'],statement=f'(WitegForest.searchMode {w} 53 .ordinary).unresolved = 0',
             axioms=['propext','Classical.choice','Quot.sound'],commands=ops)
    tmp=local/'receipt.tmp';tmp.write_text(json.dumps(rec,indent=2)+'\n');tmp.replace(local/'receipt.json')
    subprocess.run([sys.executable,str(h/'check_resume.py'),str(w)],check=True,stdout=subprocess.DEVNULL)
    print('proved',w,len(stream),sum(c['seconds'] for c in ops),max(c['max_rss_KiB'] for c in ops),flush=True)
