"""Bounded continuation for the 31 support-19 worlds explicitly released to this worker."""
import hashlib, json, os, re, subprocess, sys, tempfile, time
from pathlib import Path

BRANCH = 'research/math-fleet/w102'
BASE = '9af6cdd04a9a2657a5f42b26fec3aa12f3ab0fbe'
Z = Path('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323')
S = Z/'short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24'
T = S/'third'
PAIR = S/'fourth/pair19-24'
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
        PAIR/'search-pair-world.mjs',PAIR/'verify-geometry.mjs',PAIR/'roster.json',
        *[PAIR/f'direct-{k:04d}.json' for k in range(0,1201,100)],
        T/'signed-after-26-638208.json',S/'bare-forest/conditional-d33-18.json',S/'bare-forest/conditional-native-binaries.json',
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
def normalized(raw, world, keys):
    q=json.loads(raw)
    assert q['specimen']==323 and q['condition']==[1297,33] and q['world']==world
    assert q['geometry_baseline']=='794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954'
    assert q['signed_baseline']=='fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c'
    assert [r['keys'] for r in q['results']]==keys
    assert q['open']==[r['keys'][1] for r in q['results'] if r['physical']['status']=='bounded' and r['intersection']['status']=='bounded']
    return digest(json.dumps(q,sort_keys=True,separators=(',',':')).encode())
def publish(root,raw,pre):
    path=PAIR/f'plane-world-{root}.json'
    for attempt in range(24):
        old=latest(); validate_inputs(old); previous=at(old,path)
        if previous is not None:
            if normalized(previous,root,pre)!=normalized(raw,root,pre):
                raise RuntimeError('Conflicting existing scientific result')
            return
        with tempfile.TemporaryDirectory() as work:
            env=dict(os.environ,GIT_INDEX_FILE=work+'/index')
            git('read-tree',old,env=env)
            blob=git('hash-object','-w','--stdin',data=raw).stdout.decode().strip()
            git('update-index','--add','--cacheinfo','100644,'+blob+','+str(path),env=env)
            tree=git('write-tree',env=env).stdout.decode().strip()
            child=git('-c','user.name=W102 support-24 proof worker','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com',
                      'commit-tree',tree,'-p',old,'-m',f'mo-460505: resolve joint native plane conflicts in support19 world {root}').stdout.decode().strip()
            assert git('diff-tree','--no-commit-id','--name-only','-r',child).stdout.decode().splitlines()==[str(path)]
            push=git('push','origin',child+':refs/heads/'+BRANCH,check=False)
            if push.returncode==0:
                assert at(child,path)==raw
                print('published',root,child,flush=True);return
        # A receive-pack race may report 'cannot lock ref' without a standard
        # fast-forward message. Inspect the actual ref and never force a push.
        observed=latest(); saved=at(observed,path)
        if saved is not None:
            assert normalized(saved,root,pre)==normalized(raw,root,pre)
            return
        if observed==old:raise RuntimeError(push.stderr.decode()[:500])
        time.sleep(min(4,0.3*(attempt+1)))
    raise RuntimeError('W102 fast-forward contention')
def run():
    changed=git('diff-tree','--no-commit-id','--name-only','-r','HEAD').stdout.decode().splitlines()
    if len(changed)!=1 or not re.fullmatch(re.escape(str(PAIR))+'/requests/worlds-[a-z0-9-]+[.]json',changed[0]):
        raise RuntimeError('An immutable scoped world request is required')
    req=json.loads(Path(changed[0]).read_bytes())
    assert req['science']==BASE and req['branch']==BRANCH and req['scope']=='D33/1660/native19-and-24'
    assert digest(Path(__file__).read_bytes())==req['worker_sha256']
    git('fetch','--quiet','--depth=1','origin',BASE)
    scratch=Path(os.environ['RUNNER_TEMP'])/'paired-worlds'
    for path in paths():
        data=at(BASE,path)
        if data is None:raise RuntimeError('Missing frozen input '+str(path))
        target=scratch/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
    worlds={}
    for k in range(0,1201,100):
        for row in json.loads((scratch/PAIR/f'direct-{k:04d}.json').read_bytes())['records']:
            if row['record']['status']=='no_direct_contradiction':
                worlds.setdefault(row['world'],[]).append(row['keys'])
    ordered=sorted(worlds,key=lambda i:(len(worlds[i]),i))
    assert len(ordered)==59 and sum(map(len,worlds.values()))==718
    owned=ordered[28:]
    assert owned==req['worlds'] and ordered[:28]==req['other_owner_worlds']
    assert req['case_count']==sum(len(worlds[i]) for i in owned)
    old=latest();validate_inputs(old);checked={}
    for world in owned:
        b=at(old,PAIR/f'plane-world-{world}.json')
        if b is not None:
            checked[str(world)]=normalized(b,world,worlds[world])
    for name,expected in req.get('known_checkpoints',{}).items():
        assert checked.get(name)==expected, 'A known checkpoint is missing or changed'
    if len(checked)==len(owned):
        print('All scoped worlds already have matching scientific receipts.');return
    env=dict(os.environ,W102_NATIVE_59984=str(scratch/'native-59984.bin'))
    subprocess.run([sys.executable,str(scratch/BANK/'decode-native-59984.py'),str(scratch/BANK/'native-59984-physical.json'),env['W102_NATIVE_59984']],check=True)
    deadline=time.monotonic()+180*60
    for world in owned:
        if str(world) in checked:continue
        if time.monotonic()>deadline:break
        filename=str(scratch/f'world-{world}.json')
        subprocess.run(['node','--max-old-space-size=2048','search-pair-world.mjs',str(world),filename],cwd=scratch/PAIR,env=env,check=True)
        subprocess.run(['node','--max-old-space-size=2048','verify-geometry.mjs',filename],cwd=scratch/PAIR,env=env,check=True)
        raw=Path(filename).read_bytes()
        key=normalized(raw,world,worlds[world]);publish(world,raw,worlds[world]);checked[str(world)]=key
    print(json.dumps({'completed':len(checked),'scope':len(owned),'remaining':len(owned)-len(checked)}),flush=True)
if __name__=='__main__':run()
