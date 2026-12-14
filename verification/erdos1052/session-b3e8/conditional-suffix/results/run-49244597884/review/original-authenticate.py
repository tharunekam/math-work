#!/usr/bin/env python3
"""Authenticate actual hosted prefix artifacts; never execute Lean or mutate refs."""
import hashlib
import io
import json
import re
import stat
import tarfile
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent
CONFIG = json.loads((ROOT/'download.private.json').read_text())
ALLOWED = {'propext','Classical.choice','Quot.sound'}
sha = lambda b: hashlib.sha256(b).hexdigest()

def bound(data, record, label):
    assert len(data) == record['bytes'], (label,'bytes')
    assert sha(data) == record['sha256'], (label,'sha256')

summaries = []
for cfg in CONFIG:
    out = ROOT/cfg['variant']
    out.mkdir(exist_ok=True)
    archive = out/'artifact.zip'
    if not archive.exists():
        with urllib.request.urlopen(cfg['url'],timeout=60) as response:
            data = response.read()
        bound(data,cfg,'artifact')
        archive.write_bytes(data)
    else:
        bound(archive.read_bytes(),cfg,'artifact')
    files = {}
    inventory = []
    with zipfile.ZipFile(archive) as z:
        assert len({m.filename for m in z.infolist()}) == len(z.infolist())
        for m in z.infolist():
            p = PurePosixPath(m.filename)
            assert not p.is_absolute() and '..' not in p.parts and '\\' not in m.filename
            assert not stat.S_ISLNK(m.external_attr >> 16)
            if m.is_dir():
                continue
            data = z.read(m)
            assert len(data) == m.file_size
            files[m.filename] = data
            inventory.append({'path':m.filename,'bytes':len(data),'sha256':sha(data),'crc32':m.CRC})
    for path, record in cfg['transport_inventory'].items():
        bound(files[path],record,'transport '+path)
    status = json.loads(files['status.json'])
    manifest = json.loads(files['gate-manifest.json'])
    binding = json.loads(files['source-binding.json'])
    assert status['status'] in ['CONDITIONAL_PREFIX_VERIFIED','PRUNED_CONDITIONAL_PREFIX_VERIFIED']
    assert binding['harness_commit'] == 'ab2c89cdaefefead0c0eb674a718757d1d0bbbfa'
    assert str(binding['github_run_id']) == str(cfg['run'])
    assert str(binding['github_run_attempt']) == '1'
    assert status['original_mode_row_obligations'] == status['original_literal_values'] == 922
    assert status['original_literal_table_equalities'] == 24
    assert status['original_rows'] == {'ordinary':849,'six_holes':73}
    assert status['all_row_premises_remain_explicit'] is True
    assert status['concrete_row_closures_supplied'] == 0 and status['full_H3_proof'] is False
    assert status['stock_verdict'] is None
    for field, path in [('commands_sha256_at_acceptance','commands.json'),
        ('source_binding_sha256','source-binding.json'),('source_transform_sha256','source-transform.json'),
        ('literal_contract_source_sha256','literal-contract-source.json'),
        ('dependency_pins_sha256','dependency-pins.json'),('native_imports_sha256','native-imports.json'),
        ('memory_policy_sha256','memory-policy.json')]:
        assert sha(files[path]) == status[field],field
    for field,path in [('driver_sha256','check.py'),('gate_manifest_sha256','gate-manifest.json'),
                       ('workflow_sha256','workflow.yml')]:
        assert sha(files[path]) == binding[field],field
    commands=json.loads(files['commands.json'])
    streams=0
    for c in commands:
        assert c['exit_code']==0
        for key in ['stdout','stderr','resources']:
            r=c[key]
            bound(files[PurePosixPath(r['path']).name],r,'command '+c['name']+' '+key)
            streams+=1
    module_objects=json.loads(files['module-objects.json'])
    audit_names=[]
    for module in manifest['compile_order']:
        entry=module_objects[module]
        assert entry['strict_compile_passed'] and entry['kernel_replay_passed']
        source=files['modules/'+module+'.lean']
        bound(source,entry['source'],'compiled source '+module)
        bound(source,manifest['package_files'][module+'.lean'],'source manifest '+module)
        for r in entry['objects']:
            bound(files['modules/'+PurePosixPath(r['path']).name],r,'native object '+module)
        command=next(c for c in commands if c['name']=='compile-'+module)
        for flag in ['-j1','-DElab.async=false','-DwarningAsError=true','--json']:
            assert flag in command['argv']
        assert not any(arg.startswith('-M') for arg in command['argv'])
        assert command['timeout_seconds']==1200
        replay=next(c for c in commands if c['name']=='kernel-'+module)
        assert replay['argv']==['leanchecker','-v',module] and replay['timeout_seconds']==1200
        assert files['kernel-'+module+'.stderr']==b''
        assert 'replaying '+module in files['kernel-'+module+'.stdout'].decode().splitlines()
        names=[]
        for line in files['compile-'+module+'.stdout'].decode().splitlines():
            msg=json.loads(line)
            assert msg['severity']=='information',msg
            pattern=r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            match=re.fullmatch(pattern,msg['data'],re.S)
            assert match,msg
            name=match.group(1)
            axioms={x.strip() for x in (match.group(2) or '').split(',') if x.strip()}
            assert axioms<=ALLOWED
            line_number=msg['pos']['line']
            source_line=source.decode().splitlines()[line_number-1].strip()
            assert source_line.startswith('#print axioms ')
            printed=source_line[len('#print axioms '):]
            assert name==printed or name.endswith('.'+printed)
            audit=next(a for a in status['axiom_audits'] if a['name']==name)
            assert audit['module']==module and set(audit['axioms'])==axioms
            assert audit['source_line']==line_number
            names.append(name)
        assert names==manifest['required_axiom_reports'][module]
        audit_names+=names
    assert len(audit_names)==len(set(audit_names))==32
    native=json.loads(files['native-imports.json'])
    native_files={}
    native_inventory=[]
    with tarfile.open(fileobj=io.BytesIO(files['native-imports.tar.gz']),mode='r:gz') as tar:
        for member in tar.getmembers():
            path=PurePosixPath(member.name)
            assert not path.is_absolute() and '..' not in path.parts
            assert not member.issym() and not member.islnk()
            if member.isdir():
                continue
            assert member.isfile() and member.name not in native_files
            data=tar.extractfile(member).read()
            assert len(data)==member.size
            native_files[member.name]=data
            native_inventory.append({'path':member.name,'bytes':len(data),'sha256':sha(data)})
    for r in native:
        matches=[data for path,data in native_files.items() if PurePosixPath(path).name==PurePosixPath(r['path']).name]
        assert len(matches)==1,('native import copies',r['path'],len(matches))
        bound(matches[0],r,'native import')
    assert len(native_files)==len(native)
    text_count=0
    for path,data in files.items():
        try:
            data.decode('utf-8')
        except UnicodeDecodeError:
            continue
        if '\x00' in data.decode('utf-8'):
            continue
        target=out/'text'/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        text_count+=1
    summary={'schema':'e1052-actual-prefix-root-artifact-review-v1',
        'session_id':'sess-20261214-0606-b3e8','variant':cfg['variant'],'run_id':cfg['run'],
        'artifact_id':cfg['artifact_id'],'artifact_bytes':cfg['bytes'],'artifact_sha256':cfg['sha256'],
        'zip_members_authenticated':len(files),'zip_uncompressed_bytes':sum(len(b) for b in files.values()),
        'text_files_saved':text_count,'transport_text_files':len(cfg['transport_inventory']),
        'commands':len(commands),'raw_streams_authenticated':streams,'exact_named_axiom_reports':32,
        'native_canonical_inputs':len(native),'compiled_modules':2,'kernel_replays':2,
        'prefix_bytes':status['compiled_prefix_bytes'],'source_commit':binding['harness_commit'],
        'status':'ACTUAL_SOURCE_COMMAND_AXIOM_ARCHIVE_RECONCILIATION_PASSED',
        'concrete_row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None,
        'new_Lean_execution':False}
    (out/'archive-inventory.json').write_text(json.dumps(inventory,indent=2)+'\n')
    (out/'native-archive-inventory.json').write_text(json.dumps(native_inventory,indent=2)+'\n')
    (out/'root-review.json').write_text(json.dumps(summary,indent=2)+'\n')
    summaries.append(summary)
    print(json.dumps(summary),flush=True)
(ROOT/'root-reviews.json').write_text(json.dumps(summaries,indent=2)+'\n')
