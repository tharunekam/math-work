"""Authenticate and expose two original native outputs. This reader runs no Lean or discovery."""
from pathlib import Path
from zipfile import ZipFile
import base64,hashlib,json,lzma,os,re,shutil,subprocess,sys,time

REPO='repos/tharunekam/math-work/'
BRANCH='research/math-fleet/w113'
WK=Path('research/math-fleet/workers/w113')
ROOT=Path(os.environ['RUNNER_TEMP'])/'uniform-cycle-readback'
TARGET=ROOT/WK/'checks'/'original-uniform-cycle-readback'
ALLOWED={'propext','Quot.sound','Classical.choice'}
INPUTS=[
    (47547083750,'b6416c34b89a5b885279e51bd470d4348ccacc35','success',15950837478,167121,
     '9629c61d99588dbb11a0e63c18d68bc3c15d0df99bf66426aea6071657635471','w113-uniform-two-'),
    (47546973883,'1008bd33d20f5525d20694022cf0d94774689b55','failure',15950227580,995028,
     '416b8fc769d6c94d15d392a9e8fa09866f27f9f75d00c954923a4d788cc177ec','w113-original-cycle-balls-')]

def sha(b):return hashlib.sha256(b).hexdigest()
def write(p,d):p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
def api(path,body=None,method='POST'):
    args=['gh','api',REPO+path]
    if body is not None:args.extend(['--method',method,'--input','-'])
    return json.loads(subprocess.check_output(args,input=None if body is None else json.dumps(body).encode()))
def trace(log,names,claims):
    text=log.decode()
    assert set(names)==set(claims) and 'sorryAx' not in text
    for n in names:
        match=re.search(re.escape(n)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S)
        assert match,n
        axs=sorted(k.strip() for k in (match[1] or '').split(',') if k.strip())
        assert axs==sorted(claims[n]) and set(axs)<=ALLOWED
def audit_zip(spec):
    run,head,conclusion,aid,size,digest,prefix=spec
    r=api('actions/runs/'+str(run));a=api('actions/artifacts/'+str(aid))
    assert (r['head_sha'],r['status'],r['conclusion'],r['head_branch'])==(head,'completed',conclusion,BRANCH)
    assert not a['expired'] and a['workflow_run']['id']==run and a['workflow_run']['head_sha']==head
    assert (a['name'],a['size_in_bytes'],a['digest'])==(prefix+head,size,'sha256:'+digest)
    raw=subprocess.check_output(['gh','api',REPO+'actions/artifacts/'+str(aid)+'/zip'])
    assert len(raw)==size and sha(raw)==digest
    f=TARGET/(str(aid)+'-original.zip')
    f.write_bytes(raw)
    with ZipFile(f) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        inventory={n:{'bytes':len(z.read(n)),'sha256':sha(z.read(n))} for n in z.namelist()}
        if conclusion=='success':
            rec=json.loads(z.read('receipt.json'));num=json.loads(z.read('enumeration.json'))
            src=z.read('UniformTwo.lean');obj=z.read('UniformTwo.olean');log=z.read('native.log')
            d=Path('uniform')/WK/'uniform-two'
            assert (r['id'],head)==(rec['run'],rec['source_commit'])
            assert src==(d/'UniformTwo.lean').read_bytes() and rec['source_sha256']==sha(src)=='eb5c4a3fe86306480feed689bce2ea7f66c8cd79bd8bdc9f34547ec6ebcc84cb'
            assert sha(log)==rec['log_sha256'] and sha(obj)==rec['olean_sha256'] and rec['exit']==0
            assert rec['command']==['lean','-j1','-DautoImplicit=false','-o','UniformTwo.olean','UniformTwo.lean']
            assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in rec['lean']
            assert num==rec['enumeration']==json.loads((d/'enumeration.json').read_bytes()) and (num['endpoint_count'],num['minimizers'],num['minimum'])==(12012,76,12)
            assert rec['minimum_undirected_normalized']=='3/169'
            names=['exact_edge_set','exact_evaluation','enumeration_size','all_endpoints_checked',
                   'minimum_lower','sharp','normalized_lower','attained_minimum']
            trace(log,['VegaUniformTwo.'+n for n in names],rec['axioms'])
            (TARGET/'UniformTwo.olean.xz').write_bytes(lzma.compress(obj,preset=3))
            (TARGET/'UniformTwo.lean').write_bytes(src)
            (TARGET/'UniformTwo.log').write_bytes(log)
            write(TARGET/'uniform-native.json',rec)
            print('UNIFORM_ORIGINAL',json.dumps({'object':sha(obj),'axioms':rec['axioms'],'minimum':'3/169'}),flush=True)
        else:
            path=Path('static')/WK/'notes/vega-uniform'
            req=json.loads((path/'cycle-ball-request.json').read_bytes())
            rt=json.loads(z.read('runtime.json'));claim=req['original_runtime']
            assert (rt['zip'],rt['sha256'],rt['bridge_olean'])==(claim['artifact_id'],claim['zip_sha256'],req['registered_object_sha256'])
            assert claim['lean_revision'] in rt['runtime']['lean']
            mods=json.loads(z.read('modules.json')); good=mods['accepted'];bad=mods['errors']
            assert set(bad)=={'CycleControlSound'} and len(good)==17
            rows={m['module']:m for m in req['modules']}
            assert set(rows)==set(good)|set(bad)
            for n,rec in good.items():
                assert rec==json.loads(z.read(n+'.json')) and rec['exit']==0
                assert rec['command']==['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
                assert rec['source_sha256']==sha(z.read(n+'.lean'))==rows[n]['sha256']
                log=z.read(n+'.log');assert sha(log)==rec['stdout_sha256']
                trace(log,rows[n]['theorems'],rec['axioms'])
                if n+'.olean' in inventory:assert inventory[n+'.olean']['sha256']==rec['olean_sha256']
                if rows[n]['theorems']:assert n+'.olean' in inventory
            arith=json.loads(z.read('original-arithmetic-replay.json'))
            for pg,name in [('orbit_envelopes.mjs','all-cycles.json'),('verify_control_table.mjs','all-controls.txt')]:
                expected=next(r['sha256'] for r in req['data'] if r['source'].endswith('/'+name))
                assert sha(z.read(name+'.replayed'))==arith[pg]==expected
            name='CycleControlSound'
            log=z.read(name+'.log'); source=(Path('static')/WK/rows[name]['source']).read_bytes()
            assert sha(source)==rows[name]['sha256']
            if name+'-failed.json' in inventory:
                failure=json.loads(z.read(name+'-failed.json'))
                assert failure['exit']!=0 and failure['source_sha256']==sha(source) and failure['stdout_sha256']==sha(log)
            else:
                failure={'post_compile_diagnostic':bad[name],'source_sha256':sha(source),'stdout_sha256':sha(log)}
            (TARGET/(name+'-failed.lean')).write_bytes(source)
            (TARGET/(name+'-failed.log')).write_bytes(log)
            write(TARGET/(name+'-failed.json'),failure)
            for n in ['CycleRayBalls','CycleFiniteControls','CycleProfileOrder','RayBernstein']:
                (TARGET/(n+'.lean')).write_bytes(z.read(n+'.lean'))
                (TARGET/(n+'.log')).write_bytes(z.read(n+'.log'))
                (TARGET/(n+'.olean.xz')).write_bytes(lzma.compress(z.read(n+'.olean'),preset=3))
            assert 'VegaCycleBalls.all_original_balls' in good['CycleRayBalls']['axioms']
            summary={'original_conclusion':'failure','accepted':good,'failed':bad,'arithmetic':arith,
                     'available_original_objects':[n for n in good if n+'.olean' in inventory]}
            write(TARGET/'cycle-native.json',summary)
            print('CYCLE_ORIGINAL',json.dumps({'accepted':len(good),'balls':good['CycleRayBalls']['olean_sha256'],
                'finite_controls':good['CycleFiniteControls']['olean_sha256']}),flush=True)
            print('ORIGINAL_CYCLE_DIAGNOSTIC\n'+log.decode(),flush=True)
        write(TARGET/(str(aid)+'-receipt.json'),{'run':run,'head':head,'artifact':aid,'source_conclusion':conclusion,
              'archive_bytes':size,'archive_sha256':digest,'members':inventory})
def publish():
    assert all((TARGET/(str(t[3])+'-receipt.json')).exists() for t in INPUTS)
    entries=[]
    for f in sorted(TARGET.iterdir()):
        raw=f.read_bytes()
        node={'path':f.relative_to(ROOT).as_posix(),'mode':'100644','type':'blob'}
        if f.suffix in ('.zip','.xz'):
            obj=api('git/blobs',{'encoding':'base64','content':base64.b64encode(raw).decode()})['sha']
            assert obj==hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
            node['sha']=obj
        else:node['content']=raw.decode()
        entries.append(node)
    for attempt in range(10):
        prev=api('git/ref/heads/'+BRANCH)['object']['sha'];old=api('git/commits/'+prev)['tree']['sha']
        tree=api('git/trees',{'base_tree':old,'tree':entries})['sha']
        if tree==old:
            print('ORIGINAL_READBACK_COMMIT',prev,flush=True);return
        c=api('git/commits',{'tree':tree,'parents':[prev],
            'message':'Preserve the original sharp uniform minimum and the 66 original physical ball objects'})['sha']
        try:
            api('git/refs/heads/'+BRANCH,{'sha':c,'force':False},'PATCH')
            print('ORIGINAL_READBACK_COMMIT',c,flush=True);return
        except subprocess.CalledProcessError:
            if api('git/ref/heads/'+BRANCH)['object']['sha']==prev:raise
            time.sleep(2)
    raise RuntimeError('concurrent updates prevented readback publication')
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='publish':publish()
    else:
        TARGET.mkdir(parents=True,exist_ok=True)
        for input_row in INPUTS:audit_zip(input_row)
