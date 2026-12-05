"""Authenticate the committed input checksums against downloaded GitHub Actions workflow artifacts."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import tarfile
import zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def audit(path, expected_bytes, expected_sha):
    data=path.read_bytes()
    assert len(data)==expected_bytes and sha(data)==expected_sha
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        assert archive.testzip() is None
        members=set(archive.namelist())
        result={'bytes':len(data),'sha256':expected_sha,'members':len(members)}
        is_lower='certificate-hashes.txt' in members
        log_hashes='certificate-hashes.txt' if is_lower else 'hashes.txt'
        summary_file='lean-version.txt' if is_lower else 'version.txt'
        result['lean_version']=archive.read(summary_file).decode().strip()
        hashes=dict((line.split(maxsplit=1)[1].lstrip('*'),line.split(maxsplit=1)[0])
                    for line in archive.read(log_hashes).decode().splitlines())
        result['kernel_hashes']=hashes
        if is_lower:
            result['canonical_reductions']=archive.read('reductions.txt').decode().splitlines()
            assert len(result['canonical_reductions'])==2
            assert any('dd49c05b3afc32e386c348a6f35401b48b15ed43' in line
                       for line in result['canonical_reductions'])
            result['formal_conjectures']=archive.read('revisions.txt').decode().strip()
            assert result['formal_conjectures']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
            result['canonical_dependencies']=archive.read('dependencies.txt').decode().splitlines()
            assert any('0df444a360eaa60ab8c11dca51a86af692955474' in line
                       for line in result['canonical_dependencies'])
        objects={}
        objpack='canonical-objects.tar.xz' if is_lower else 'ordinary-objects.tar.xz'
        if objpack in members:
            packed=archive.read(objpack)
            result['object_pack']={'name':objpack,'bytes':len(packed),'sha256':sha(packed)}
            with tarfile.open(fileobj=io.BytesIO(packed),mode='r:xz') as files:
                for item in files:
                    assert item.isfile() and item.name.endswith('.olean')
                    assert item.name not in objects and not Path(item.name).is_absolute() and '..' not in Path(item.name).parts
                    objects[item.name]=sha(files.extractfile(item).read())
        for name in sorted(members):
            if name.endswith(('.lean','.olean')):
                digest=sha(archive.read(name))
                if name in hashes: assert hashes[name]==digest, name
                if name.endswith('.olean'):
                    if name in objects: assert objects[name]==digest, name
                    objects[name]=digest
        if objpack in members:
            for module,digest in hashes.items():
                if module.endswith('.olean'): assert objects[module]==digest,module
        result['actual_object_hashes']=objects
        result['target_modules']={}
        names=['OuterCore','allLocal102','LowerTwentyOne','H4TwentyOne'] if is_lower else ['UpperBase','FastPair','PairGlobal','PairTable','Upper23','Final96']
        for module in names:
            if module+'.log' in members:
                result['target_modules'][module]={'source_sha256':hashes.get(module+'.lean'),
                       'olean_sha256':objects.get(module+'.olean'),
                       'raw_stdout':archive.read(module+'.log').decode().splitlines()}
        if is_lower: result['physical_audit']=json.loads(archive.read('native-physical-sources.json'))
        if not is_lower: result['partition']=archive.read('search-partition.txt').decode().splitlines()
        return result

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('archive',type=Path);p.add_argument('bytes',type=int);p.add_argument('sha256')
    p.add_argument('report',type=Path)
    args=p.parse_args()
    out=audit(args.archive,args.bytes,args.sha256)
    args.report.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:out[k] for k in ('bytes','sha256','members','lean_version')}))
    for module,receipt in out['target_modules'].items(): print(module,receipt['olean_sha256'],receipt['raw_stdout'][-3:])
