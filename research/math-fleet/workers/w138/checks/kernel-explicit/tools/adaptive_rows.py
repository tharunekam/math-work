"""Replay missing eight-row blocks on pinned Lean, splitting a failed block at declaration boundaries."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time,sys
root=Path(__file__).resolve().parent
directory=root/'explicit-blocks/3d3bf392fd32-8'
ram=Path('/dev/shm/w47-singleton-runtime')
lean='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'
env=dict(os.environ,LD_PRELOAD=str(ram/'libleanshared.so'),LD_LIBRARY_PATH=str(ram),LEAN_PATH='/tmp/w138-lean-init-overlay')
version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
digest=lambda b:hashlib.sha256(b).hexdigest()

def prove_fragment(source,raw,n,w,body):
    cut=directory/f'Fragment{n}x{w}.lean'
    cut.write_text(body)
    receipt=cut.with_suffix('.json')
    fingerprint=digest(cut.read_bytes())
    if receipt.exists():
        prev=json.loads(receipt.read_text())
        if prev.get('accepted') and prev['source_sha256']==fingerprint:return prev
    command=[lean,'-j1','-DwarningAsError=true','--json',str(cut)]
    start=time.monotonic()
    timestamp=datetime.now(timezone.utc).isoformat()
    try:
        p=subprocess.run(command,capture_output=True,env=env,timeout=130)
        code=p.returncode
        log=p.stdout+p.stderr
    except subprocess.TimeoutExpired as e:
        code=124;log=(e.stdout or b'')+(e.stderr or b'')
    diagnostics=[json.loads(s) for s in log.decode().splitlines() if s.startswith('{')]
    audits=[m['data'] for m in diagnostics if 'axioms' in m.get('data','')]
    accepted=code==0 and len(audits)==w and all(m.get('severity') not in ('error','warning') for m in diagnostics) and all('does not depend on any axioms' in a or a.endswith('[propext]') for a in audits)
    r=dict(accepted=accepted,code=code,elapsed=time.monotonic()-start,started=timestamp,first=n,rows=w,source_sha256=fingerprint,original_block_sha256=raw,command=command,audits=audits,stdout_stderr=log.decode(),lean_version=version)
    receipt.write_text(json.dumps(r,indent=2)+'\n')
    return r

def run_block(off,k,s,orig_sha):
    chunks=re.split(r'(?=^def antecedents\d+ : List Clause)',s.rsplit('end W138Explicit',1)[0],flags=re.M)
    prefix,*decls=chunks
    assert len(decls)==k
    results=[]
    def go(first,parts):
        n=off+first
        width=len(parts)
        doc=prefix+''.join(parts)+'end W138Explicit\n'
        res=prove_fragment(s,orig_sha,n,width,doc)
        if res['accepted']:
            results.append(res)
            return True
        if width==1:
            return False
        half=width//2
        return go(first,parts[:half]) and go(first+half,parts[half:])
    success=go(0,decls)
    return success,results

for identity in sorted(directory.glob('*.identity.json'),key=lambda p:int(p.name[5:].split('.')[0])):
    d=json.loads(identity.read_text());n=d['offset']
    target=directory/f'block{n}.checked.json'
    if target.exists() and json.loads(target.read_text()).get('accepted'):continue
    src=directory/f'Block{n}.lean'
    h=digest(src.read_bytes());assert h==d['source_sha256']
    for attempt in range(3):
        ok,calls=run_block(n,d['rows'],src.read_text(),h)
        if ok:break
        if attempt<2:time.sleep(12)
    if not ok:
        print('resource or kernel failure on',n,flush=True)
        continue
    fs=[{'file':f'Fragment{x["first"]}x{x["rows"]}.lean','receipt':f'Fragment{x["first"]}x{x["rows"]}.json'} for x in calls]
    record=dict(accepted=True,rows=d['rows'],offset=n,code=0,elapsed=sum(x['elapsed'] for x in calls),started=calls[0]['started'],lean_version=version,
                source_sha256=h,cnf_sha256=d['cnf_sha256'],trace_sha256=d['lrat_sha256'],identity_sha256=digest(identity.read_bytes()),
                fragments=fs,checks=len(calls),audits=[a for r in calls for a in r['audits']],stdout_stderr=''.join(r['stdout_stderr'] for r in calls))
    assert len(record['audits'])==d['rows']
    target.write_text(json.dumps(record,indent=2)+'\n')
    print(n,d['rows'],len(calls),round(record['elapsed'],2),flush=True)
