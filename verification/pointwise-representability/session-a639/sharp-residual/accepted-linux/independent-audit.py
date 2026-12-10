"""Read-only audit of the exact Sun sharp-residual archive at deddf15f."""
import base64, hashlib, io, json, re, sys, zipfile
from pathlib import Path

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest()

def verify(archive, declared_hash, declared_size):
    assert sha(archive)==declared_hash and len(archive)==declared_size
    table = {}
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        assert z.testzip() is None
        for i in z.infolist():
            if i.is_dir(): continue
            assert i.filename not in table and ".." not in Path(i.filename).parts
            table[i.filename]=z.read(i)
    sums={line[66:]:line[:64] for line in table['SHA256SUMS'].decode().splitlines() if line}
    assert sums == {k:sha(v) for k,v in table.items() if k!='SHA256SUMS'}
    r=json.loads(table['receipt.json'])
    q=json.loads(table['request.json'])
    assert r['source_commit']=='deddf15fa7513a8d1ee0d19b8a8e018ac53c2926'
    assert r['source_tree']=='70617128c21946c1a37b49b24b1f2ab29db88c49'
    assert r['session']==q['session']=='sess-20261210-0037-a639'
    assert not r['registered_problem_solved'] and not r['official_checker_run']
    assert r['runtime']['mathlib']==q['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
    assert r['runtime']['formal']==q['formal']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert 'version 4.33.1,' in r['runtime']['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in r['runtime']['lean_version']
    assert blob(table["committed-harness.stdout"])==r['harness_git_blob']=='8358ae866fa27c90aace32ba83cf4075e1f7e4ed'
    assert table['committed-request.stdout']==table['request.json']
    assert blob(table['request.json'])=='9577096d5671a379c0e457076da7561b5cee742b'
    assert table['source-commit.stdout'].decode().strip()==r['source_commit']
    assert table['source-tree.stdout'].decode().strip()==r['source_tree']
    assert len(r['runtime']['package_pins'])==9
    for name,rev in r["runtime"]["package_pins"].items():
        assert table["package-"+name+".stdout"].decode().strip()==rev
    assert r['kind']=='sun_sharp_residual'
    assert r['source_checkpoint']==q['source_checkpoint']=='e23959b9391b1aa5dc17ccd84c5ed50d3651d172'
    assert r['request_sha256']==sha(table['request.json'])
    assert not r.get('inline_reports')
    assert [s['git_blob'] for s in q['sources']]==['bbef6f6f9396bf0daa1b6ef6e955a0c2b0590586','49552de269844efd2668a9a0b9ee0bae6e12ba30']
    commands=r['commands']
    for c in commands:
        for f in ('stdout','stderr'): assert sha(table[c[f]])==c[f+'_sha256']
    by_step={c['stdout'][:-7]:c for c in commands}
    assert len(by_step)==len(commands)
    assert len(r['sources'])==len(q['sources'])==2
    assert sum(len(x['public_theorems']) for x in q['sources'])==5
    assert sum(len(x['private_theorems']) for x in q['sources'])==6
    objects={}
    source_details=[]
    for i,(s,u) in enumerate(zip(r['sources'],q['sources']),1):
        assert all(s[k]==v for k,v in u.items())
        src=table['project/'+s['staged_path']]
        assert src==table['committed-source-'+str(i)+'.stdout']
        assert sha(src)==s['sha256'] and blob(src)==s['git_blob']
        step=by_step['compile-'+str(i)]
        assert step['exit_code']==0 and step['command'][-1]==s['staged_path']
        assert '-DwarningAsError=true' in step['command'] and '-DElab.async=false' in step['command']
        if i==2: assert set(['-DautoImplicit=false','-DrelaxedAutoImplicit=false'])<=set(step['command'])
        assert s['compile']=='passed'
        assert not table[step['stderr']]
        messages=table[step['stdout']].decode().splitlines()
        assert not messages
        source_details.append(dict(module=s['module'],git_blob=s['git_blob'],exit_code=step['exit_code'],seconds=step['seconds'],stdout_bytes=len(table[step['stdout']]),stderr_bytes=len(table[step['stderr']])))
        for p,digest in s['objects'].items():
            assert sha(table['project/'+p])==digest
            objects[p]=digest
    assert source_details[-1]['git_blob']=='49552de269844efd2668a9a0b9ee0bae6e12ba30'
    assert sorted(s['module'] for s in r['sources'])==r['reachable_source_modules']
    contract=r['contract']['module']
    assert contract=='SunSharpResidualA639Contract'
    assert sha(table['project/'+contract+'.lean'])==r['contract']['source_sha256']==q['contract_sha256']
    assert sha(table['project/'+contract+'.olean'])==r['contract']['olean_sha256']
    assert by_step['exact-contract-compile']['exit_code']==0 and not table['exact-contract-compile.stdout'] and not table['exact-contract-compile.stderr']
    assert by_step['named-theorem-audit']['exit_code']==0
    assert list(r['contract']['theorems'])==[contract+'.'+n for n in ('large_pair','norm_below','sharp')]
    assert len(commands)==22
    names=r['audit_names']
    assert names==q['audit_names']==list(r['named_axioms'])
    assert len(names)==len(set(names))==8
    messages=sorted([json.loads(m) for m in table['named-theorem-audit.stdout'].decode().splitlines()],key=lambda m:m['pos']['line'])
    assert len(messages)==2*len(names)
    audit=table['project/SunSharpResidualA639Audit.lean'].decode().splitlines()
    for i,name in enumerate(names):
        a,b=messages[2*i:2*i+2]
        rec=r['named_axioms'][name]
        assert a['severity']==b['severity']=='information'
        assert audit[a['pos']['line']-1]=='#check @_root_.'+name
        assert audit[b['pos']['line']-1]=='#print axioms _root_.'+name
        assert a['data']==rec['type'] and a['data'].split(" :",1)[0].lstrip("@")==name
        assert b['data'].strip()==rec['report']
        actual=rec['report']
        if actual=="'"+name+"' does not depend on any axioms": axioms=set()
        else:
            m=re.fullmatch(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",actual)
            assert m
            axioms={v.strip() for v in m[1].split(',') if v.strip()}
        assert axioms==set(rec['axioms']) and axioms<={'Classical.choice','Quot.sound','propext'}
    last=commands[-1]
    assert last['command'][1:]==['--fresh','--verbose',contract]
    assert all(c['exit_code']==0 for c in commands[:-1])
    if r['state']=='accepted':
        assert last['exit_code']==0 and ('replaying '+contract+' with --fresh') in table[last['stdout']].decode()
        assert all(sha(table['project/'+p])==digest for p,digest in r['compiled_objects'].items())
    else:
        assert r['state']=='failed' and last['exit_code']!=0
    return dict(session=r['session'],run_id=48464072885,job_id=148871470849,source_commit=r['source_commit'],source_tree=r['source_tree'],zip_sha256=declared_hash,zip_bytes=declared_size,zip_git_blob=blob(archive),zip_members=len(table),verified_members={p:sha(b) for p,b in table.items()},state=r['state'],source_builds=source_details,commands_verified=len(commands),compiler_object_count=len(objects),contract=r['contract'],named_report_count=len(names),messages_verified=len(messages),last_command=last,failure=r.get('failure'),registered_problem_solved=False,official_checker_run=False)
if __name__=='__main__':
    path,digest,size=sys.argv[1:4]
    print(json.dumps(verify(Path(path).read_bytes(),digest,int(size)),indent=2))
