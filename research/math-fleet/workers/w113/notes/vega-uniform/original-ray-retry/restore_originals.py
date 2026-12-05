"""Reconstruct every authentic original 481-ray input without re-running a finite policy proof."""
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

STANDARD = {'propext','Classical.choice','Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def j(z,name):
    return json.loads(z.read(name))

def expected_names(pivot):
    prefix=f'RayP{pivot:02d}'
    leaves=2**(9-int(pivot>=4))//16
    groups=2**(5-int(pivot>=8))
    return [prefix+'S'+f'{i:02d}' for i in range(leaves)]+[prefix+'G'+f'{i:02d}' for i in range(groups)]+[prefix]

def native_trace(text,targets,claims):
    assert set(claims)==set(targets) and 'sorryAx' not in text
    for theorem,claimed in claims.items():
        pref=re.escape(theorem)+r"'? "
        hit=re.search(pref+r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
        if hit:
            actual=sorted(x.strip() for x in hit.group(1).split(',') if x.strip())
        else:
            assert re.search(pref+'does not depend on any axioms',text),theorem
            actual=[]
        assert actual==sorted(claimed) and set(actual)<=STANDARD

def put(path,content):
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_bytes(content)

def registered(z,n,row,entry,formal,output):
    source,binary,log=(z.read(n+e) for e in ('.lean','.olean','.log'))
    assert sha(source)==row['sha256']==entry['source_sha256'] and sha(binary)==entry['olean_sha256']
    assert sha(log)==entry['stdout_sha256'] and j(z,n+'.json')==entry
    assert entry['exit']==0 and entry['command']==['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
    native_trace(log.decode(),row['theorems'],entry['axioms'])
    for suffix,body in (('.lean',source),('.olean',binary),('.log',log),('.json',z.read(n+'.json'))):
        put(output/(n+suffix),body)
        if suffix in ('.lean','.olean'):put(formal/(n+suffix),body)
    return entry

def pivots(z,plan,passed,formal,output):
    directory='policy-shards/'
    records=j(z,'complete-policy-inputs.json')
    points={row['pivot']:row for row in records['current_root_checks']}
    assert set(points)==set(range(13)) and records['policy_count']==53248
    assert len(records['current_root_checks'])==13
    guard=passed['C00PrimitiveGuard']['olean_sha256']
    kernel=passed['RayPolicyKernel']['olean_sha256']
    assert records['registered_primitive_object']==guard
    names=['RayPolicySteps']+[n for p in range(13) for n in expected_names(p)]
    assert len(names)==622 and len(set(names))==622
    binaries={}
    states={}
    for n in names:
        entry=j(z,directory+n+'.json')
        source,binary,log=(z.read(directory+n+e) for e in ('.lean','.olean','.log'))
        assert (sha(source),sha(binary),sha(log),entry['native_exit'])==(
            entry['source_sha256'],entry['object_sha256'],entry['log_sha256'],0),n
        bind=entry['binding']
        assert bind['kernel_source']==passed['RayPolicyKernel']['source_sha256'] and bind['kernel_object']==kernel
        assert bind['primitive_guard_object']==guard and plan['lean_revision'] in bind['compiler']
        if entry.get('command'):
            command=entry['command']
            assert Path(command[0]).name=='lean' and '-o' in command,n
            assert Path(command[command.index('-o')+1]).name==n+'.olean' and Path(command[-1]).name==n+'.lean',n
        assert b'sorryAx' not in log and b'error:' not in log
        if n=='RayPolicySteps':
            assert source==(output/'RayPolicySteps.lean').read_bytes()
        binaries[n]=sha(binary); states[n]=entry
        put(formal/(n+'.olean'),binary)
        if n=='RayPolicySteps' or re.fullmatch(r'RayP\d{2}',n):
            for suffix in ('.lean','.olean','.json','.log'):
                put(output/'original-pivot-roots'/(n+suffix),z.read(directory+n+suffix))
    imports=dict(binaries)
    imports['RayPolicyKernel']=kernel
    for n,entry in states.items():
        source=z.read(directory+n+'.lean').decode()
        deps=re.findall(r'^import\s+(\w+)\s*$',source,re.M)
        assert all(d in imports for d in deps),n
        actual={d:imports[d] for d in deps}
        original=entry.get('dependency_objects')
        if original is None:
            assert set(actual)=={'RayPolicyKernel'}
            original={'RayPolicyKernel':entry['binding']['kernel_object']}
        assert original==actual,n
    for p in range(13):
        name=f'RayP{p:02d}';scope=expected_names(p)
        root=j(z,directory+name+'-accepted.json')
        assert root['pivot']==p and root['native_exit']==0 and root['certified_policy_count']==4096
        assert root['theorem']==f'VegaRayPolicies.pivot{p}' and root['axioms']==[]
        assert root['modules']=={n:states[n] for n in scope}
        assert root['step_object']==binaries['RayPolicySteps'] and root['object_sha256']==binaries[name]
        assert points[p]['root_object_sha256']==binaries[name]==plan['pivot_root_sha256'][str(p)]
        assert points[p]['module_count']==len(scope) and root['binding']==states[name]['binding']
        native_trace(z.read(directory+name+'.log').decode(),[root['theorem']],{root['theorem']:[]})
        put(output/'original-pivot-roots'/(name+'-accepted.json'),z.read(directory+name+'-accepted.json'))
    put(output/'complete-policy-inputs.json',z.read('complete-policy-inputs.json'))
    return {'pivots':13,'distinct_policies':53248,'pivot_nodes':621,'shared_step_module':1,
        'policy_recompilations':0,'root_objects':plan['pivot_root_sha256'],
        'objects':{n:{'source_sha256':row['source_sha256'],'object_sha256':binaries[n],
                      'log_sha256':row['log_sha256']} for n,row in states.items()}}

def recover(packet,plan,request,formal,output):
    raw=Path(packet).read_bytes()
    assert len(raw)==plan['source_archive']['bytes'] and sha(raw)==plan['source_archive']['sha256']
    passed={}
    keys={r['module']:r for r in request['modules']}
    with ZipFile(packet) as z:
        assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())
        old=j(z,'modules.json')
        assert set(old['accepted'])==set(plan['retained_registered_modules'])
        assert set(old['errors'])==set(plan['historical_diagnostics'])
        assert set(old['accepted'])|set(old['errors'])==set(keys)
        for n in plan['retained_registered_modules']:
            passed[n]=registered(z,n,keys[n],old['accepted'][n],formal,output)
        for n,detail in old['errors'].items():
            if n in plan['originating_repairs']:
                fail=j(z,n+'-failed.json')
                assert fail['source_sha256']==keys[n]['sha256'] and fail['exit']!=0
                assert fail['stdout_sha256']==sha(z.read(n+'.log'))
                put(output/'original-diagnostics'/(n+'.log'),z.read(n+'.log'))
            else:
                assert detail['failed_prerequisites']==[i for i in keys[n]['imports'] if i in old['errors']],n
        arith=z.read('insert-transitions.json')
        expected=next(r['sha256'] for r in request['data'] if r['source'].endswith('/insert-transitions.json'))
        assert sha(arith)==expected
        put(output/'insert-transitions.json',arith)
        dynamic=pivots(z,plan,passed,formal,output)
        explicit=None
        if 'explicit-original-half.json' in z.namelist():
            ex=j(z,'explicit-original-half.json'); name='RayExplicitMinimum'
            assert ex['weight_denominator']==82 and ex['mass_numerator']==41 and ex['unordered_edge_numerator']==82
            assert ex['capacity_object_sha256']==passed['C00PrimitiveGuard']['olean_sha256']
            explicit=registered(z,name,request['explicit_witness'],ex['module'],formal,output)
            put(output/'explicit-original-half.json',z.read('explicit-original-half.json'))
        put(output/'original-import-provenance.json',z.read('physical-graph-inputs.json'))
    put(output/'original-reuse.json',json.dumps({'archive':plan['source_archive'],
        'registered':{n:r['olean_sha256'] for n,r in passed.items()},
        'explicit_witness':None if explicit is None else explicit['olean_sha256'],
        'insert_transitions_sha256':expected,'dynamic':dynamic},indent=2,sort_keys=True).encode()+b'\n')
    return passed,explicit,dynamic
