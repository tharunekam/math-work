"""Compile the fixed 171-module finite theorem on its isolated read-only GitHub Actions branch."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

BRANCH = 'refs/heads/verification/mo316208-c90-67tiles-e88d2515-20261204'
PACKET = 'cleanup/mo316208-upper-cap-support-998114cb'
SOURCE = f'{PACKET}/cap-review/exact67'
REQUEST = f'{PACKET}/verification-cap67/request.json'
DRIVER = f'{PACKET}/verification-cap67/verify_c90_67.py'
WORKFLOW = '.github/workflows/mo316208-c90-67tiles.yml'
NAME = 'ExactTileC90All.noEligibleDegreeCover'
MANIFEST_SHA = 'ff53baecd9944b25c21fca14da0a14fa06ecdc5df6bade480562aa57917e58a6'
TRACE_INPUT_SHA = '4ae669c3c291603e05e74a8fd28a00f18d165393f10e317e4778631b793a5d9f'
TOOLCHAIN = 'lean-4.33.1-linux'
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
RELEASE_SHA = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
URL = f'https://github.com/leanprover/lean4/releases/download/v4.33.1/{TOOLCHAIN}.tar.zst'
BASE = ['ExactCoverTrace', 'ExactTileC90Geometry', 'ExactTileC90Quartets']
TRACES = [f'Trace{i:03d}' for i in range(67)]
SUMS = [f'Sum{i:03d}' for i in range(1,200,2)]
TOP = 'AllC90Quartets'
MODULES = BASE + TRACES + SUMS + [TOP]
REQUEST_DATA = {'schema': 1, 'verify': NAME, 'source_manifest_sha256': MANIFEST_SHA}
AUDIT = """import AllC90Quartets

example : ∀ {S a b c d : Int}, _root_.ExactTileC90All.Eligible S a b c d →
    ∀ chosen : _root_.ExactTileC90All.Tile → Prop,
      ¬ _root_.ExactTileC90All.DegreeCover (_root_.ExactTileC90All.crossing S a b c d) chosen :=
  @_root_.ExactTileC90All.noEligibleDegreeCover

open ExactTileC90All

example {S a b c d : Int} (chosen : Tile → Prop)
    (odd : S % 2 = 1)
    (parity : ∀ x, x ∈ [a,b,c,d] → x % 2 = 0)
    (openSlots : ∀ x, x ∈ [a,b,c,d] → free [] true x = true ∧ free [] false (S-x) = true)
    (ordered : a < b ∧ b < c ∧ c < d)
    (cancels : neutral S a b c d = true)
    (nonzero : ∀ t, chosen t → t.scale ≠ 0)
    (legal : ∀ t, chosen t → fits (crossing S a b c d) t = true)
    (covers : ∀ outgoing u, free (crossing S a b c d) outgoing u = true →
      ∃ t, chosen t ∧ u ∈ slots t outgoing)
    (disjoint : ∀ x y, chosen x → chosen y → x ≠ y → ∀ outgoing u,
      ¬ (u ∈ slots x outgoing ∧ u ∈ slots y outgoing)) : False :=
  @_root_.ExactTileC90All.noEligibleDegreeCover S a b c d
    ⟨odd, parity, openSlots, ordered, cancels⟩ chosen ⟨nonzero, legal, covers, disjoint⟩

#print axioms _root_.ExactTileC90All.noEligibleDegreeCover
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_hash(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def manifest_files(raw):
    require(sha(raw)==MANIFEST_SHA, 'source-manifest hash mismatch')
    m=json.loads(raw)
    files=m['files']
    require(set(files)=={name+'.lean' for name in MODULES} and len(files)==171,'incorrect module set')
    require((m['input_sha256'],m['trace_chunks'],m['odd_sum_chunks'],m['trace_nodes'])==
            (TRACE_INPUT_SHA,67,100,513),'incorrect trace provenance/counts')
    require(all(re.fullmatch('[0-9a-f]{64}',v) for v in files.values()),'invalid module digest')
    return files


def parse_axioms(messages):
    expected_line=AUDIT.splitlines().index(f'#print axioms _root_.{NAME}')+1
    found=[]
    for m in messages:
        pos=m.get('pos',{})
        if (m.get('severity')!='information' or m.get('caption') or Path(m.get('fileName','')).name!='Audit.lean'
            or pos.get('line')!=expected_line or pos.get('column')!=0):
            continue
        data=m.get('data','').strip()
        empty=f"'{NAME}' does not depend on any axioms"
        match=re.fullmatch(r"'"+re.escape(NAME)+r"' depends on axioms:\s*\[([^\]]+)\]",data)
        require(data==empty or match is not None,'invalid axiom report at audited command')
        found.append([] if data==empty else [v.strip() for v in match[1].split(',')])
    require(len(found)==1,'expected one theorem-specific axiom result')
    atoms=found[0]
    require(set(atoms)<={'propext','Classical.choice','Quot.sound'} and len(set(atoms))==len(atoms),
            f'unapproved or repeated axiom {atoms}')
    return atoms


def validate_imports(sources):
    ready={'Std'}
    for batch in [[n] for n in BASE]+[TRACES,SUMS,[TOP]]:
        for name in batch:
            imports=re.findall(r'^import ([A-Za-z0-9_]+)$',sources[name].decode().split('\nnamespace')[0],re.M)
            require(imports and set(imports)<=ready,f'{name} has a dependency outside its compile stage')
        ready.update(batch)


def run():
    out=Path(os.environ['RUNNER_TEMP'])/'c90-67-evidence'
    source_copy=out/'sources'
    logs=out/'logs'
    for folder in (source_copy,logs):
        folder.mkdir(parents=True,exist_ok=True)
    deadline=monotonic()+78*60
    info=dict(kind='finite_c90_67_degree_cover_research_lemma',theorem=NAME,status='verification_failed',
              research_lemma_checked=False,canonical_mo316208_checked=False,publication_ready=False,
              event_sha=os.environ.get('GITHUB_SHA'),ref=os.environ.get('GITHUB_REF'),run_id=os.environ.get('GITHUB_RUN_ID'),
              attempt=os.environ.get('GITHUB_RUN_ATTEMPT'),requested_manifest_sha256=MANIFEST_SHA,
              workers=3,lean_threads_per_process=1,steps={},inputs={})
    stage='identity'

    def git(*args):
        return subprocess.check_output(['git',*args],timeout=30)

    def bound(rel,target):
        raw=git('show',f"{info['event_sha']}:{rel}")
        path=Path(rel)
        require(path.is_file() and not path.is_symlink() and path.read_bytes()==raw,f'checkout mismatch: {rel}')
        info['inputs'][rel]={'sha256':sha(raw),'bytes':len(raw),
            'git_blob':hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()}
        target.write_bytes(raw)
        return raw

    def execute(label,argv,cwd,env,timeout):
        t0=monotonic()
        remaining=deadline-t0
        require(remaining>0,'total 78-minute verification deadline reached')
        seconds=min(timeout,remaining)
        rec={'command':argv,'timeout_seconds':round(seconds,2)}
        info['steps'][label]=rec
        stdout=logs/(label+'.stdout')
        with stdout.open('wb') as fout,(logs/(label+'.stderr')).open('wb') as ferr:
            try:
                p=subprocess.run(argv,cwd=cwd,env=env,timeout=seconds,stdin=subprocess.DEVNULL,
                                 stdout=fout,stderr=ferr,check=False)
                rec['exit']=p.returncode
            except subprocess.TimeoutExpired:
                rec['timed_out']=True
                raise
            finally:
                rec['seconds']=round(monotonic()-t0,3)
        require(p.returncode==0,f'{label} exited {p.returncode}; see raw logs')
        return stdout

    def lean_messages(log):
        msgs=[json.loads(line) for line in log.read_bytes().splitlines() if line.strip()]
        require(all(isinstance(m,dict) for m in msgs),'invalid Lean JSON diagnostic')
        require(not any(m.get('severity')=='error' for m in msgs),f'Lean error in {log.name}')
        require(not any(m.get('severity')=='warning' and 'sorry' in str(m.get('data','')).lower() for m in msgs),
                f'Lean reported a sorry warning in {log.name}')
        return msgs

    try:
        head=info['event_sha']
        require(os.environ.get('GITHUB_REPOSITORY')=='tharunekam/math-work' and info['ref']==BRANCH and
                os.environ.get('GITHUB_EVENT_NAME')=='push','incorrect repository, ref or event')
        require(re.fullmatch('[0-9a-f]{40}',head or '') and git('rev-parse','HEAD').decode().strip()==head,
                'event and checkout revision differ')
        driver=bound(DRIVER,out/'verify_c90_67.py')
        require(sha(driver)==os.environ.get('C90_67_DRIVER_SHA256'),'driver hash mismatch')
        bound(WORKFLOW,out/'workflow.yml')
        request=json.loads(bound(REQUEST,out/'request.json'))
        require(type(request.get('schema')) is int and request==REQUEST_DATA,'request mismatch')
        require(os.environ.get('C90_67_MANIFEST_SHA256')==MANIFEST_SHA,'workflow manifest mismatch')
        stage='source'
        files=manifest_files(bound(SOURCE+'/source-manifest.json',out/'source-manifest.json'))
        sources={}
        for name in MODULES:
            leaf=name+'.lean'
            raw=bound(SOURCE+'/'+leaf,source_copy/leaf)
            require(sha(raw)==files[leaf],f'manifest mismatch for {leaf}')
            sources[name]=raw
        validate_imports(sources)
        (out/'Audit.lean').write_text(AUDIT)
        with TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temporary:
            work=Path(temporary)
            home=work/'home';home.mkdir()
            build=work/'build';build.mkdir()
            env={'HOME':str(home),'LANG':'C.UTF-8','PATH':'/usr/bin:/bin'}
            stage='official_toolchain'
            archive=work/(TOOLCHAIN+'.tar.zst')
            execute('download',['curl','--fail','--silent','--show-error','--location','--retry','2','--max-time',
                                '420','--output',str(archive),URL],work,env,480)
            info.update(official_release_url=URL,release_bytes=archive.stat().st_size,release_sha256=file_hash(archive))
            require(info['release_bytes']==570405234 and info['release_sha256']==RELEASE_SHA,'Lean archive mismatch')
            execute('extract',['tar','--zstd','-xf',str(archive)],work,env,240)
            archive.unlink()
            lean=work/TOOLCHAIN/'bin/lean'
            env.update(PATH=str(lean.parent)+':'+env['PATH'],LEAN_PATH=str(build))
            version=execute('version',[str(lean),'--version'],build,env,30).read_text().strip()
            require('version 4.33.1' in version and LEAN_COMMIT in version,'unexpected Lean version')
            info['lean_version']=version
            for name,raw in sources.items():
                (build/(name+'.lean')).write_bytes(raw)
            def compile_one(name):
                leaf=name+'.lean'
                obj=build/(name+'.olean')
                require(not obj.exists() and file_hash(build/leaf)==files[leaf],f'unclean compiler input: {name}')
                log=execute(name,[str(lean),'--threads=1','--json','-o',obj.name,leaf],build,env,1200)
                lean_messages(log)
                require(obj.is_file() and obj.stat().st_size>0,f'missing new object {name}')
                info['steps'][name].update(olean_bytes=obj.stat().st_size,olean_sha256=file_hash(obj))
                print('checked '+name,flush=True)

            def compile_group(names):
                # At most three running or enqueued. A failure stops new dispatch;
                # the other bounded in-flight checks finish and retain diagnostics.
                todo=iter(names)
                with ThreadPoolExecutor(max_workers=3) as pool:
                    active={pool.submit(compile_one,next(todo)) for _ in range(min(3,len(names)))}
                    while active:
                        done,active=wait(active,return_when=FIRST_COMPLETED)
                        for result in done:
                            result.result()
                        for _ in done:
                            name=next(todo,None)
                            if name is not None:
                                active.add(pool.submit(compile_one,name))

            stage='foundations'
            for name in BASE:
                compile_one(name)
            stage='traces';compile_group(TRACES)
            stage='sums';compile_group(SUMS)
            stage='root';compile_one(TOP)
            stage='type_and_axioms'
            (build/'Audit.lean').write_text(AUDIT)
            log=execute('audit',[str(lean),'--threads=1','--json','-o','Audit.olean','Audit.lean'],build,env,180)
            info['axioms']=parse_axioms(lean_messages(log))
            require((build/'Audit.olean').is_file() and (build/'Audit.olean').stat().st_size>0,'no audit object')
            require(all(file_hash(build/(n+'.lean'))==files[n+'.lean'] for n in MODULES),'source changed during verification')
            info.update(compiled_modules=len(MODULES),audited_source_sha256=sha(AUDIT.encode()),
                        audit_olean_sha256=file_hash(build/'Audit.olean'),status='research_lemma_verified',
                        research_lemma_checked=True)
    except Exception as e:
        info.update(failure_stage=stage,error=f'{type(e).__name__}: {e}')
        print(info['error'],file=sys.stderr,flush=True)
    finally:
        (out/'research-verdict.json').write_text(json.dumps(info,indent=2,sort_keys=True)+'\n')
        paths=sorted(p for p in out.rglob('*') if p.is_file() and p.name!='SHA256SUMS')
        (out/'SHA256SUMS').write_text(''.join(f'{file_hash(p)}  {p.relative_to(out)}\n' for p in paths))
    return 0 if info['research_lemma_checked'] else 1


if __name__=='__main__':
    sys.exit(run())
