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
RESULT = ROOT / 'final-reader-focused-tests.json'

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
        (ROOT/'focused-missing-input-refusal.json').write_bytes(failure.read_bytes())
        (ROOT/'focused-missing-input-refusal.stdout').write_bytes(first.stdout)
        (ROOT/'focused-missing-input-refusal.stderr').write_bytes(first.stderr)
        before=binding(failure)
        again=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10)
        assert again.returncode!=0 and binding(failure)==before and b'Refusing to overwrite' in again.stderr
        cases.append({'name':'actual reader preserves truthful missing-input refusal with require-pass','passed':True,'expected':'reject','observed_exit':first.returncode})
        cases.append({'name':'actual reader refuses existing output without mutation','passed':True,'expected':'reject','observed_exit':again.returncode})
        refusal={'argv':argv,'exit_code':first.returncode,'stdout':binding(ROOT/'focused-missing-input-refusal.stdout'),
                 'stderr':binding(ROOT/'focused-missing-input-refusal.stderr'),'report':binding(ROOT/'focused-missing-input-refusal.json')}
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
