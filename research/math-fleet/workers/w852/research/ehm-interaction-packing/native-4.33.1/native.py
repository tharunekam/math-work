from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,resource,subprocess
p=Path(__file__).resolve().parent
lean=Path('/workspace/scratch/659b5f8257d7/lean-replay/lean-4.33.1-linux/bin/lean')
env=os.environ.copy()
env.pop('LD_LIBRARY_PATH',None)
env.update(LD_PRELOAD='/dev/shm/w16-core-lib-4331/libleanshared.so',LEAN_NUM_THREADS='1',LEAN_PATH='/dev/shm/w383-full-init:/workspace/scratch/82b69a118bf2/runtime-recovery/objects:/dev/shm/w16-lean-core-4331')
h=lambda b:hashlib.sha256(b).hexdigest()
def digest(path):
 with open(path,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
assert digest(env['LD_PRELOAD'])==digest(lean.parent.parent/'lib/lean/libleanshared.so')=='23d636cac1cadcba37beac30eff9b9b20d66cee726cf5defb4ae39f1284a3e5a'
version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
cmd=[str(lean),'-j1','-M5700','-DElab.async=false','-DwarningAsError=true','--json','-o','InteractionNative.olean','InteractionNative.lean']
start=datetime.now(timezone.utc).isoformat()
result=subprocess.run(cmd,cwd=p,env=env,capture_output=True)
end=datetime.now(timezone.utc).isoformat()
(p/'stdout.jsonl').write_bytes(result.stdout);(p/'stderr.txt').write_bytes(result.stderr)
(p/'exit-status.txt').write_text(str(result.returncode)+'\n')
source=(p/'InteractionNative.lean').read_text()
messages=[json.loads(l) for l in result.stdout.decode().splitlines() if l.startswith('{')]
audits={}
for row in messages:
 found=re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",row.get('data','').strip())
 if found:audits[found[1]]=[i.strip() for i in (found[2] or '').split(',') if i.strip()]
expected=set(re.findall(r'^#print axioms (\S+)\s*$',source,re.M))
errors=[r.get('data','')[:700] for r in messages if r.get('severity')!='information']
ok=result.returncode==0 and not result.stderr and not errors and set(audits)==expected and all(set(ans)<={'propext','Classical.choice','Quot.sound'} for ans in audits.values())
receipt=dict(accepted=ok,source_sha256=h(source.encode()),compiler=version,compiler_sha256=digest(lean),preloaded_official_library_sha256=digest(env['LD_PRELOAD']),LEAN_PATH=env['LEAN_PATH'],command=cmd,cwd=str(p),started_utc=start,finished_utc=end,extra_import_scope=source.split('namespace OrdinalRay')[0].strip(),exit_status=result.returncode,named_audits=audits,expected_count=len(expected),stdout_sha256=h(result.stdout),stderr_sha256=h(result.stderr),max_rss_kb=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,object_sha256=digest(p/'InteractionNative.olean') if ok else None)
(p/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(ok,result.returncode,len(audits),errors[:8],result.stderr.decode()[:300],flush=True)

