#!/usr/bin/env python3
"""Focused offline reader tests, never a native proof/artifact acceptance run."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / 'controls/authenticate_final_receipt.py'
INPUTS = ROOT.parent / 'eligibility'
RESULT = ROOT / 'final-reader-focused-tests-final.json'

def binding(path):
    raw=path.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def main():
    if RESULT.exists():raise FileExistsError(RESULT)
    spec=importlib.util.spec_from_file_location('reviewed_final_reader',SOURCE)
    reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
    cases=[]
    def case(name,fn,reject=False):
        try:
            result=fn()
        except Exception as error:
            if not reject:raise
            cases.append({'name':name,'passed':True,'expected':'reject','observed':type(error).__name__+': '+str(error)})
        else:
            if reject:raise AssertionError('Unexpected acceptance: '+name)
            cases.append({'name':name,'passed':True,'expected':'pass','observed':'pass'})
    metadata={k:json.loads((INPUTS/('actual-'+name+'.json')).read_bytes()) for k,name in [('run','run'),('jobs','jobs'),('artifacts','artifacts')]}
    metadata['artifact']=next(a for a in metadata['artifacts']['artifacts'] if a['id']==reader.FINAL_ARTIFACT_ID)
    case('actual original REST metadata passes identity-only gate',lambda:reader.bind_metadata(metadata,reader.Audit()))
    mutations=[
        ('foreign native head',lambda x:x['run'].__setitem__('head_sha','0'*40)),
        ('wrong native attempt',lambda x:x['run'].__setitem__('run_attempt',2)),
        ('failed native job',lambda x:x['jobs']['jobs'][0].__setitem__('conclusion','failure')),
        ('foreign native job head',lambda x:x['jobs']['jobs'][0].__setitem__('head_sha','0'*40)),
        ('missing original job',lambda x:x['jobs']['jobs'].pop()),
        ('wrong selected artifact',lambda x:x['artifact'].__setitem__('id',1)),
        ('expired original artifact',lambda x:x['artifacts']['artifacts'][0].__setitem__('expired',True)),
        ('foreign artifact head',lambda x:x['artifacts']['artifacts'][0]['workflow_run'].__setitem__('head_sha','0'*40)),
        ('missing original artifact',lambda x:x['artifacts']['artifacts'].pop()),
        ('duplicate original artifact identity',lambda x:x['artifacts']['artifacts'][1].__setitem__('id',x['artifacts']['artifacts'][0]['id'])),
        ('incorrect final digest',lambda x:x['artifact'].__setitem__('digest','sha256:'+'0'*64)),
    ]
    for name,mutate in mutations:
        data=copy.deepcopy(metadata);mutate(data)
        case(name,lambda data=data:reader.bind_metadata(data,reader.Audit()),True)
    with tempfile.TemporaryDirectory(prefix='e128-final-reader-fixtures-',dir=ROOT) as td:
        temp=Path(td)
        case('separate reviewed control and receipt roots accepted',lambda:reader.code_origin_scope(temp/'control',temp/'receipt',reader.Audit()))
        case('pinned archived control code is refused before import',lambda:reader.code_origin_scope(temp/'receipt/control',temp/'receipt',reader.Audit()),True)
        case('harness inside receipt rejected despite outside controlroot',lambda:reader.code_origin_scope(temp/'control',temp/'control'/reader.PREFIX/'harness',reader.Audit()),True)
        adapter,harness=temp/'adapter',temp/'harness'
        adapter.mkdir();harness.mkdir()
        allowed=[adapter/'bundles.py',harness/'common.py']
        for path in allowed:path.write_bytes(b'# inert import-scope fixture; never executed\n')
        case('exact import tree accepted before any import',lambda:reader.import_tree_scope(adapter,harness,allowed,reader.Audit()))
        shadow=adapter/'shutil.py';shadow.write_bytes(b'raise RuntimeError("must never execute")\n')
        case('pre-import unpinned standard-library shadow rejected',lambda:reader.import_tree_scope(adapter,harness,allowed,reader.Audit()),True)
        shadow.unlink()
        package=harness/'shutil';package.mkdir();shadow=package/'__init__.py';shadow.write_bytes(b'raise RuntimeError("must never execute")\n')
        case('pre-import unpinned package shadow rejected',lambda:reader.import_tree_scope(adapter,harness,allowed,reader.Audit()),True)
        shadow.unlink();package.rmdir()
        shadow=adapter/'shutil.cpython-311-x86_64-linux-gnu.so';shadow.write_bytes(b'not a native executable')
        case('pre-import unpinned native extension rejected',lambda:reader.import_tree_scope(adapter,harness,allowed,reader.Audit()),True)
        shadow.unlink()
        cache=harness/'__pycache__';cache.mkdir()
        case('pre-import bytecode directory rejected',lambda:reader.import_tree_scope(adapter,harness,allowed,reader.Audit()),True)
        cache.rmdir()
        def valid(label='valid'):
            archive=temp/(label+'.zip'); extracted=temp/(label+'-extracted');extracted.mkdir()
            (extracted/'proof').mkdir();(extracted/'proof/a.txt').write_bytes(b'transport fixture only\n')
            with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_STORED) as z:
                z.writestr('proof/a.txt',b'transport fixture only\n')
            return archive,extracted
        def inventory(archive,extracted):
            # Transport-only fixture pin, restored immediately. authenticate()
            # is never invoked and no synthetic native success is produced.
            old=reader.FINAL_ARCHIVE_BINDING
            try:
                reader.FINAL_ARCHIVE_BINDING=reader.file_binding(archive)
                return reader.zip_inventory(archive,extracted,reader.Audit())
            finally:reader.FINAL_ARCHIVE_BINDING=old
        z,d=valid();case('synthetic complete transport-only ZIP',lambda:inventory(z,d))
        z,d=valid('extra-file');(d/'extra.txt').write_bytes(b'extra')
        case('unindexed extracted file',lambda:inventory(z,d),True)
        z,d=valid('extra-dir');(d/'extra').mkdir()
        case('unindexed extracted empty directory',lambda:inventory(z,d),True)
        z,d=valid('changed-extraction');(d/'proof/a.txt').write_bytes(b'changed')
        case('extracted bytes differ from original ZIP',lambda:inventory(z,d),True)
        z,d=valid('symlink');(d/'proof/a.txt').unlink();(d/'proof/a.txt').symlink_to(temp/'outside')
        case('extracted symlink',lambda:inventory(z,d),True)
        z,d=valid('corrupt-crc');raw=bytearray(z.read_bytes());i=raw.index(b'transport fixture only');raw[i]^=1;z.write_bytes(raw)
        case('original ZIP CRC corruption',lambda:inventory(z,d),True)
        z,d=valid('traversal');
        with zipfile.ZipFile(z,'a') as archive:archive.writestr('../escape',b'x')
        case('ZIP parent traversal',lambda:inventory(z,d),True)
        z,d=valid('zip-symlink')
        info=zipfile.ZipInfo('link');info.create_system=3;info.external_attr=(stat.S_IFLNK|0o777)<<16
        with zipfile.ZipFile(z,'a') as archive:archive.writestr(info,b'proof/a.txt')
        case('ZIP symlink mode',lambda:inventory(z,d),True)
        z,d=valid('absolute')
        with zipfile.ZipFile(z,'a') as archive:archive.writestr('/absolute',b'x')
        case('absolute ZIP member',lambda:inventory(z,d),True)
        z,d=valid('directory-crc');(d/'empty').mkdir()
        with zipfile.ZipFile(z,'a') as archive:archive.writestr('empty/',b'')
        with zipfile.ZipFile(z) as archive:local_offset=archive.getinfo('empty/').header_offset
        raw=bytearray(z.read_bytes());raw[local_offset+14:local_offset+18]=(1).to_bytes(4,'little')
        pos=raw.find(b'PK\x01\x02')
        while pos>=0:
            n=int.from_bytes(raw[pos+28:pos+30],'little');e=int.from_bytes(raw[pos+30:pos+32],'little');c=int.from_bytes(raw[pos+32:pos+34],'little')
            if raw[pos+46:pos+46+n]==b'empty/':raw[pos+16:pos+20]=(1).to_bytes(4,'little');break
            pos=raw.find(b'PK\x01\x02',pos+46+n+e+c)
        assert pos>=0;z.write_bytes(raw)
        case('nonzero empty-directory ZIP CRC rejected',lambda:inventory(z,d),True)
        bad=temp/'duplicate.json';bad.write_bytes(b'{"same":1,"same":2}')
        case('duplicate JSON keys',lambda:reader.json_file(bad),True)
        failure=temp/'real-reader-refusal.json'
        argv=[sys.executable,'-I',str(SOURCE),'--control-root',str(temp/'missing-control'),'--plan',str(temp/'missing-plan'),
              '--archive',str(temp/'missing-archive'),'--receipt',str(temp/'missing-receipt'),'--metadata',str(temp/'missing-metadata'),
              '--shard-reports',str(temp/'missing-shards'),'--output',str(failure),'--require-pass']
        first=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10)
        report=json.loads(failure.read_bytes())
        assert first.returncode==1 and report['complete'] is False and report['exit_code']==1 and report['status']=='REJECTED_ORIGINAL_D2_RECEIPT_AUTHENTICATION'
        assert report['original_d2_donor_receipt_authenticated'] is False and report['new_lean_or_kernel_execution'] is False
        for suffix,raw in [('json',failure.read_bytes()),('stdout',first.stdout),('stderr',first.stderr)]:
            with (ROOT/('focused-missing-input-refusal-final.'+suffix)).open('xb') as out:out.write(raw)
        before=binding(failure)
        again=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10)
        assert again.returncode!=0 and binding(failure)==before and b'Refusing to overwrite' in again.stderr
        cases.append({'name':'actual reader preserves truthful missing-input refusal with require-pass','passed':True,'expected':'reject','observed_exit':first.returncode})
        cases.append({'name':'actual reader refuses existing output without mutation','passed':True,'expected':'reject','observed_exit':again.returncode})
        refusal={'argv':argv,'exit_code':first.returncode,'stdout':binding(ROOT/'focused-missing-input-refusal-final.stdout'),
                 'stderr':binding(ROOT/'focused-missing-input-refusal-final.stderr'),'report':binding(ROOT/'focused-missing-input-refusal-final.json')}
    tree=ast.parse(SOURCE.read_bytes())
    calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call)]
    attrs={n.func.attr for n in calls if isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='b'}
    assert {'authenticate_proof','authenticate_environment','authenticate_materialization','validate_plan'} <= attrs
    assert not {'authenticate_download','validate_bundle','import_bundles','package'} & attrs
    assert not any(isinstance(n,ast.Import) and any(a.name in {'subprocess','urllib','requests'} for a in n.names) for n in ast.walk(tree))
    cases.append({'name':'unchanged validator calls and no subprocess/network imports','passed':True,'expected':'pass','observed':'pass'})
    result={'schema_version':1,'status':'PASS_FOCUSED_OFFLINE_METADATA_TRANSPORT_REFUSAL_TESTS','reader':binding(SOURCE),
            'test_source':binding(Path(__file__)),'cases':cases,'passed':len(cases),'failed':0,'missing_input_refusal':refusal,
            'native_proof_authenticated':False,'original_zip_downloaded':False,'lean_executed':False,
            'scope':'Only real metadata identity checks, deliberately synthetic transport fixtures and genuine missing-input reader refusal. No complete-success native receipt fixture or proof acceptance was invented.'}
    RESULT.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':result['status'],'cases':len(cases),'report':binding(RESULT)},sort_keys=True))

if __name__=='__main__':main()
