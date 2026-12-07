"""Run the 93 remaining support-24 roots and fast-forward individual verified row receipts."""
import hashlib, json, os, re, subprocess, sys, tempfile, time
from pathlib import Path

BRANCH = 'research/math-fleet/w102'
BASE = 'cb15bda1410b3a3b60d4cd742b8974b6d2d30946'
Z = Path('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323')
S = Z/'short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24'
T = S/'third'
BANK = Z/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native'
PREFILES = [f'support24-third-pre-{i:03d}.json' for i in range(0,119,16)]
def git(*args,data=None,env=None,check=True):
    return subprocess.run(['git',*map(str,args)],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,check=check)
def digest(b): return hashlib.sha256(b).hexdigest()
def at(ref,path):
    r=git('show',f'{ref}:{path}',check=False);return r.stdout if r.returncode==0 else None
def latest():
    git('fetch','--quiet','--no-tags','--depth=1','origin','refs/heads/'+BRANCH)
    return git('rev-parse','FETCH_HEAD').stdout.decode().strip()
def paths():
    area=S.parent
    return [S/'complete.json',S/'domain.json',S/'verify.mjs',S/'project.py',
        T/'verify-third.mjs',T/'boundaries.json',T/'first-26-complete.json',*[T/f for f in PREFILES],
        area/'unique-primary-1660-forbidden-cells-full.json',area/'all-vector-190/compact-primary.mjs',
        area/'verify-primary-physical-third.mjs',area/'verify-local-fourth.mjs',
        area/'primary-1660-physical.json',area.parents[1]/'fixed-host-quotient.json',
        area.parents[1]/'primary-1660-physical-delta.json',
        area.parents[1]/'fragment-intersection/search-fragment-intersections.mjs',
        area.parents[1]/'fragment-intersection/verify-fragment-contradiction.mjs',
        Z/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json',
        *[Z/f'short-domain/bare-physical-flags-{i}.json' for i in (0,1150,2300,3450)],
        Z/'template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs',
        BANK/'native-59984-physical.json',BANK/'decode-native-59984.py']
def validate_inputs(old):
    if git('diff','--quiet',BASE,old,'--',*paths(),check=False).returncode:
        raise RuntimeError('Frozen proof inputs changed on W102')
def inspect(raw,root,pre):
    d=json.loads(raw); assert d['science']==BASE and d['row']==root
    assert digest(json.dumps(d['result'],separators=(',',':')).encode())==d['result_sha256']
    q=d['result'];assert q['id']==root and q['support']==pre['support']
    assert [v['id'] for v in q['children']]==pre['remaining']
    assert all(v['status'] in ('excluded_join','excluded_intersection','unclassified') for v in q['children'])
    return d
def publish(root,raw,pre):
    path=T/f'runner-results/root-{root:04d}.json'
    for attempt in range(24):
        old=latest(); validate_inputs(old); previous=at(old,path)
        if previous is not None:
            if inspect(previous,root,pre)['result_sha256']!=inspect(raw,root,pre)['result_sha256']:
                raise RuntimeError('Conflicting existing scientific result')
            return
        with tempfile.TemporaryDirectory() as work:
            env=dict(os.environ,GIT_INDEX_FILE=work+'/index')
            git('read-tree',old,env=env)
            blob=git('hash-object','-w','--stdin',data=raw).stdout.decode().strip()
            git('update-index','--add','--cacheinfo','100644,'+blob+','+str(path),env=env)
            tree=git('write-tree',env=env).stdout.decode().strip()
            child=git('-c','user.name=W102 support-24 proof worker','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com',
                      'commit-tree',tree,'-p',old,'-m',f'mo-460505: check required native continuations of D33 support-24 row {root}').stdout.decode().strip()
            assert git('diff-tree','--no-commit-id','--name-only','-r',child).stdout.decode().splitlines()==[str(path)]
            push=git('push','origin',child+':refs/heads/'+BRANCH,check=False)
            if push.returncode==0:
                assert at(child,path)==raw
                print('published',root,child,flush=True);return
        # A receive-pack race may report 'cannot lock ref' without a standard
        # fast-forward message. Inspect the actual ref and never force a push.
        observed=latest(); saved=at(observed,path)
        if saved is not None:
            assert inspect(saved,root,pre)['result_sha256']==inspect(raw,root,pre)['result_sha256']
            return
        if observed==old:raise RuntimeError(push.stderr.decode()[:500])
        time.sleep(min(4,0.3*(attempt+1)))
    raise RuntimeError('W102 fast-forward contention')
def run():
    changed=git('diff-tree','--no-commit-id','--name-only','-r','HEAD').stdout.decode().splitlines()
    if len(changed)!=1 or not re.fullmatch(re.escape(str(T))+'/requests/continuation-[a-z0-9-]+[.]json',changed[0]):
        raise RuntimeError('Unexpected trigger change')
    request=json.loads(Path(changed[0]).read_bytes())
    assert request['science']==BASE and request['branch']==BRANCH and request['scope']=='D1297=33/1660/native24'
    assert request['worker_sha256']==digest(Path(__file__).read_bytes())
    git('fetch','--quiet','--depth=1','origin',BASE)
    scratch=Path(os.environ['RUNNER_TEMP'])/'support24-proof';scratch.mkdir(exist_ok=True)
    for path in paths():
        data=at(BASE,path);assert data is not None, str(path)
        dest=scratch/path;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(data)
    work=scratch/T
    cases={}
    for name in PREFILES:
        for p in json.loads((work/name).read_bytes())['items']:
            assert p['id'] not in cases;cases[p['id']]=(name,p)
    fixed={r['id'] for r in json.loads((work/'first-26-complete.json').read_bytes())['records']}
    assert len(cases)==119 and len(fixed)==26
    todo=sorted(set(cases)-fixed,key=lambda i:(len(cases[i][1]['remaining']),i))
    assert request['roots']==todo and len(todo)==93 and sum(len(cases[i][1]['remaining']) for i in todo)==4840
    old=latest();validate_inputs(old)
    done={}
    for i in todo:
        existing=at(old,T/f'runner-results/root-{i:04d}.json')
        if existing is not None:done[str(i)]=inspect(existing,i,cases[i][1])['result_sha256']
    assert request['expected_checkpoints']==done, 'stale/repeated request; new manifest must pin current checkpoint hashes'
    if len(done)==len(todo):raise RuntimeError('all roots already checked')
    env=dict(os.environ,W102_NATIVE_59984=str(scratch/'native-59984.bin'))
    subprocess.run([sys.executable,str(scratch/BANK/'decode-native-59984.py'),str(scratch/BANK/'native-59984-physical.json'),env['W102_NATIVE_59984']],check=True)
    subprocess.run([sys.executable,'project.py','complete.json','../unique-primary-1660-forbidden-cells-full.json'],cwd=scratch/S,check=True)
    end=time.monotonic()+195*60
    for i in todo:
        if str(i) in done:continue
        if time.monotonic()>end:break
        name,pre=cases[i];outfile=scratch/f'root-{i:04d}.json'
        # Only one root is computed at once. A completed prefix is committed before
        # the next root starts. Searching also physically replays every rejection.
        subprocess.run(['node','--max-old-space-size=2048','verify-third.mjs','search',name,str(i),str(outfile)],cwd=work,env=env,check=True)
        result=json.loads(outfile.read_bytes());rb=json.dumps(result,separators=(',',':')).encode()
        row={'science':BASE,'row':i,'compulsory_support':pre['support'],'result_sha256':digest(rb),'result':result}
        packed=json.dumps(row,separators=(',',':')).encode()+b'\n';inspect(packed,i,pre);publish(i,packed,pre)
        done[str(i)]=row['result_sha256']
    print(json.dumps({'checked_on_W102':len(done),'remaining_in_scope':93-len(done)}),flush=True)
if __name__=='__main__':run()
