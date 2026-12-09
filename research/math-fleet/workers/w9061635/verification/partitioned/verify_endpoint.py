from pathlib import Path
import fcntl, hashlib, json, os, re, shutil, subprocess, time
p=Path(__file__).resolve().parent
ep=p/'endpoint'
hot=Path('/dev/shm/w9061635-endpoint')
hot.mkdir(exist_ok=True)
lock=(p/'replay'/'running.lock').open('a')
print('awaiting completed numeric replay',flush=True)
fcntl.flock(lock,fcntl.LOCK_EX)
rows=list(map(json.loads,(p/'replay-minimal'/'verified.ndjson').read_text().splitlines()))
if len(rows)!=176 or len({r['name'] for r in rows})!=176 or sum(r['candidateMultiples'] for r in rows)!=1310494:
    print('numeric replay incomplete',len(rows),flush=True)
    raise SystemExit(78)
assert rows[-1]['lastNode']==3406
cache=Path('/dev/shm/w9061635-replay-cache')
tool=p.parents[1]/'e1052-20261208/kernel-complete/lean-4.33.1-linux/bin/lean'
paths=[hot,cache,p/'replay-minimal',p/'lowmem',Path('/dev/shm/w50-4331-init')]
def config(extra=()):
    return dict(os.environ, LD_LIBRARY_PATH='/dev/shm/w50-4331-elf', LEAN_PATH=':'.join(map(str,[*paths,*extra])), LEAN_NUM_THREADS='1')
env=config()
version=subprocess.check_output([str(tool),'--version'],env=env,text=True).strip()
def h(b): return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def verify(n,body,scope,audit=None,environment=env,maxmem='1700'):
    (hot/(n+'.lean')).write_text(body)
    cmd=[str(tool),'-j1','-DElab.async=false','-M',maxmem,'-o',n+'.olean',n+'.lean']
    trials=[]
    for attempt in range(4):
        t=time.monotonic()
        proc=subprocess.run(cmd,env=environment,cwd=hot,capture_output=True,text=True)
        info={'exitCode':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr,'elapsedSeconds':round(time.monotonic()-t,3)}
        trials.append(info)
        if proc.returncode==0 or proc.returncode!=-9:break
        time.sleep(5)
    rec={'module':n,'scope':scope,'lean':version,'command':cmd,'workDirectory':str(hot),'leanPath':environment['LEAN_PATH'],'sourceSHA256':h(body.encode()),'sourceGitBlob':git(body.encode()),'attempts':trials,**trials[-1]}
    if proc.returncode==0:
        b=(hot/(n+'.olean')).read_bytes()
        assert len(b)>128 and b.startswith(b'olean'+bytes([2]))
        rec.update(objectBytes=len(b),objectSHA256=h(b))
        if audit:
            match=re.search(re.escape("'"+audit+"' depends on axioms: [")+r'([^\]]*)\]',proc.stdout)
            if match:
                axioms=[a.strip() for a in match.group(1).split(',') if a.strip()]
            else:
                assert "'"+audit+"' does not depend on any axioms" in proc.stdout,proc.stdout
                axioms=[]
            assert all(a in {'propext','Quot.sound','Classical.choice'} for a in axioms)
            rec['axioms']=axioms
    (ep/(n+'-receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
    print(n,rec['exitCode'],rec.get('axioms'),rec['stdout'][-350:],rec['stderr'][-250:],flush=True)
    return proc.returncode
pure='prelude\nimport Part175\n#check SearchPartitions.complete\n#print axioms SearchPartitions.complete\n'
(ep/'ReimportPure.lean').write_text(pure)
assert verify('ReimportPure',pure,'Re-import the joins and all numerical proof dependencies of the pure prefix-exclusion theorem.','SearchPartitions.complete')==0
model=(ep/'AdapterModel.lean').read_text()
if verify('AdapterModel',model,'Copy of the exact private-definition model, independently of canonical Mathlib imports.')!=0:
    narrowed=model.replace('import Init','prelude\nimport Init.Data.List.Basic\nimport Init.Data.Nat.Sqrt.Basic',1)
    (ep/'AdapterModelReduced.lean').write_text(narrowed)
    assert verify('AdapterModel',narrowed,'Copy of the private-definition model with a reduced standard-library import list.')==0
assert verify('PrivateModelReplayRoot',(ep/'PrivateModelReplayRoot.lean').read_text(),'Original Boolean and identically spelled registered proposition as defined in the private model, with all 1,310,494 multiples proved. This endpoint does not establish the canonical-import stock result.','OMA.solution')==0
home=Path('/home/agent/w47-a059958-env');build=home/'output'
expected={'OMAStatements.S_oeis_a059958':'fe4e716a04fa26f262fb30eaf81328526fa26b8f','OMAReductions.R_oeis_a059958_R1':'8efcf8bcbf8b14ce590069f834e99af796798c4d','OMAReductions.R_oeis_a059958_R1_H2_R1':'b8d508954554bbba9d39d0d481867810149f8d3b'}
for module,blob in expected.items():
    r=build/(module+'.json');f=build/(str(Path(*module.split('.')))+'.olean')
    if not r.is_file() or not f.is_file():
        print('awaiting canonical native parent',module,flush=True)
        raise SystemExit(0)
    row=json.loads(r.read_text());assert row['git_blob']==blob and h(f.read_bytes())==row['olean_sha256'] and row['exit_code']==0
assert verify('CanonicalReplayRoot',(ep/'CanonicalReplayRoot.lean').read_text(),'Actual three pinned original upstream modules and the complete independent kernel replay. The fork stock run is separately tracked.','OMA.solution',environment=config([build,home/'lean']),maxmem='5500')==0
