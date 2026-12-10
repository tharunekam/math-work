"""Private diagnostic: compile the exact revised prefix, stopping before OMA.solution."""
import hashlib, json, os, re, shutil, subprocess, sys, time, tarfile, zipfile, runpy
from pathlib import Path
ROOT = Path.cwd()
RESEARCH = ROOT / 'inputs'
RESULT = ROOT / 'result'
P = RESEARCH / 'verification/erdos1052/session-e6b4/h3/split-48455811204'
F = ROOT / 'formal'
EXPECTED = '119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14'
NAMES = ["WitegRegisteredStart.initial_state","WitegRegisteredBalance.from_registered","WitegRegisteredLive.initial","WitegNumericInstructions.finish","WitegRejectedCover.registered_of_rows"]

def check(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(path):
    with path.open("rb") as f: return hashlib.file_digest(f,'sha256').hexdigest()

def git(repo,*args):
    return subprocess.check_output(['git','-C',str(repo),*args],text=True).strip()

def repair(body):
    text=body.decode()
    rewrites=[
        ('  · rw [zero,Rat.mkRat_zero]; exact Rat.le_refl',
         '  · rw [zero,Rat.mkRat_zero]'),
        ('  have dist : actual.Nodup := slab_fresh.map (fun p => (p,cost p))\n    (fun _ _ ne he => ne (congrArg Prod.fst he))',
         '  have inject : Function.Injective (fun p : Nat => (p,cost p)) := by\n    intro a b h\n    exact congrArg Prod.fst h\n  have dist : actual.Nodup := slab_fresh.map inject')]
    for before,after in rewrites:
        if text.count(before)!=1:raise ValueError('nonunique proof edit')
        text=text.replace(before,after,1)
    parts=text.splitlines(keepends=True)
    hits=0
    for i in range(4402,len(parts)):
        parts[i],n=re.subn(r'([≤<])(?=[ims])',r'\1 ',parts[i])
        hits+=n
    if hits!=25:raise ValueError('wrong notation count')
    return ''.join(parts).encode()

def prepare():
    RESULT.mkdir(exist_ok=True)
    zpath=ROOT/'verified.zip'
    subprocess.run([sys.executable,'-I',str(P/'setup/reassemble.py'),str(zpath)],check=True)
    result = runpy.run_path(str(P/'setup-audit.py'))
    meta=json.loads((P/'setup/metadata.json').read_text())
    packet=result['audit'](zpath,meta)
    pins=result['pins']
    check(packet==json.loads((P/'setup/receipt.json').read_text()),'archived setup identity changed')
    (RESULT/'setup-authentication.json').write_text(json.dumps(packet,indent=2)+'\n')
    check(git(RESEARCH,'rev-parse','HEAD')=='4baee40c9254acf3be2b2acad5fee36bd3fe203f','input revision')
    check(git(F,'rev-parse','HEAD')==pins['formal_commit'],'formal repository')
    for name,rev in pins['packages'].items():
        repo=F/'.lake/packages'/name
        check(git(repo,'rev-parse','HEAD')==rev,name)
        subprocess.run(['git','-C',str(repo),'diff','--quiet','HEAD','--','*.lean'],check=True)
    subprocess.run(['git','-C',str(F),'diff','--quiet','HEAD','--','*.lean'],check=True)
    check(pins['lean_commit'] in subprocess.check_output(['lean','--version'],text=True),'Lean pin')
    # Restore ONLY the source and native facets already authenticated for the nine canonical ancestors.
    with zipfile.ZipFile(zpath) as z:
        with z.open('setup-payload.tar') as stream, tarfile.open(fileobj=stream,mode='r|') as tar:
            manifest=json.loads(z.read('setup-manifest.json'))['payload_files']
            paths={p for p in manifest if p.startswith('formal/OMAReductions/') or p.startswith('formal/.lake/build/') or p=='formal/lakefile.toml'}
            check(len(paths)==82,'unexpected canonical archive count')
            for member in tar:
                if member.name not in paths: continue
                target=ROOT/member.name
                check(member.isfile() and not target.is_symlink() and target.resolve().is_relative_to(F.resolve()),'archive path')
                target.parent.mkdir(parents=True,exist_ok=True)
                if member.name!='formal/lakefile.toml':
                    check(not target.exists(),'preexisting canonical build path')
                else:
                    check(target.read_bytes()==subprocess.check_output(['git','-C',str(F),'show','HEAD:lakefile.toml']),'initial configuration')
                with tar.extractfile(member) as inp, target.open('wb') as out: shutil.copyfileobj(inp,out)
                check(sha(target)==manifest[member.name]['sha256'],'restored byte identity')
                paths.remove(member.name)
            check(not paths,'incomplete restore')
    revised=RESULT/'Revised.txt'
    subprocess.run([sys.executable,'-I',str(P/'derive.py'),str(RESEARCH/'lemmas/numeric-primes-58f9/Registered.lean'),
                    str(RESEARCH/'lemmas/WitegRegisteredStart.lean'),str(RESEARCH/'lemmas/WitegRegisteredBalance.lean'),str(revised)],check=True)
    body=revised.read_bytes()
    check(sha(revised)=='5a0756e999e364534980e1d66aa747ef00af51e20a9c833b3d95a3c5b66e9289','exact derivative')
    body=repair(body)
    check(hashlib.sha256(body).hexdigest()=='2341eac2bff3d81eec8fec4cf2a36c0db10587ab0d8f7150f56b510bb6ff9ea8','exact integrated repair')
    revised.write_bytes(body)
    marker=b'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\ntheorem OMA.solution : '
    check(body.count(marker)==1,'unexpected proof boundary')
    prefix=body.split(marker)[0]+b'\n'+b''.join(('#print axioms '+n+'\n').encode() for n in NAMES)
    check(hashlib.sha256(prefix).hexdigest()==EXPECTED and b'theorem OMA.solution' not in prefix,'wrong diagnostic source')
    (RESULT/'H3Bridge.lean').write_bytes(prefix)
    (F/'H3Bridge.lean').write_bytes(prefix)
    (RESULT/'omitted-final-proof.txt').write_bytes(body[len(body.split(marker)[0]):])
    print('Exact diagnostic ready; final Boolean computations and OMA.solution are excluded.',flush=True)

def run():
    check(sha(F/'H3Bridge.lean')==EXPECTED==sha(RESULT/'H3Bridge.lean'),'input changed')
    env=dict(os.environ)
    # Keep the staged source-only OMAReductions directory behind Lake's actual library roots.
    lake_path=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=F,text=True).strip()
    env['LEAN_PATH']=lake_path+os.pathsep+str(F)
    records=[]
    def command(name,cmd):
        start=time.monotonic()
        out=RESULT/(name+'.stdout')
        err=RESULT/(name+'.stderr')
        stats=RESULT/(name+'.resources')
        with out.open('wb') as o, err.open('wb') as e:
            child=subprocess.run(['/usr/bin/time','-v','-o',str(stats),'timeout','--kill-after=30s','1200s']+cmd,cwd=F,env=env,stdout=o,stderr=e)
        records.append(dict(name=name,cmd=cmd,exit=child.returncode,seconds=time.monotonic()-start,stdout=sha(out),stderr=sha(err),resources=sha(stats)))
        (RESULT/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
        print(json.dumps(records[-1]),flush=True)
        if child.returncode:
            print(out.read_text(errors='replace')[-14000:],err.read_text(errors='replace')[-2000:],flush=True)
            raise SystemExit(child.returncode)
    command('compile',['lean','-j1','--json','-o','H3Bridge.olean','H3Bridge.lean'])
    msgs=[json.loads(l) for l in (RESULT/'compile.stdout').read_text().splitlines() if l.strip()]
    check(not any(m['severity']=='error' for m in msgs),'compiler diagnostics')
    reports=[]
    for name in NAMES:
        matched=[' '.join(m['data'].split()) for m in msgs if m['severity']=='information' and m['data'].startswith("'"+name+"' ")]
        check(len(matched)==1,'named audit count '+name)
        report=matched[0]
        if report!="'"+name+"' does not depend on any axioms":
            m=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",report)
            check(m and set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'},'unexpected axiom: '+report)
        reports.append(report)
    command('kernel',['leanchecker','-v','H3Bridge'])
    shutil.copyfile(F/'H3Bridge.olean',RESULT/'H3Bridge.olean')
    receipt=dict(diagnostic='prefix only; not a solution',proof_prefix_sha256=EXPECTED,olean_sha256=sha(RESULT/'H3Bridge.olean'),
                 commands=records,axioms=reports,warnings=sum(m['severity']=='warning' for m in msgs),
                 exact_boolean_verifiers_evaluated=False,stock_verdict=None)
    (RESULT/'prefix.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)

if __name__=='__main__':
    if sys.argv[1]=='prepare': prepare()
    elif sys.argv[1]=='check': run()
    else: raise SystemExit('expected prepare or check')
