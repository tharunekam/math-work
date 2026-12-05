"""Seal a checked retained-root interval, including its ordinary source, checker output and objects."""
import argparse,hashlib,io,json,tarfile
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('first',type=int);ap.add_argument('work',type=Path);ap.add_argument('source_commit')
    a=ap.parse_args();w=a.work; folder=w/f'bound-{a.first}';src=folder/'source';obj=folder/'objects'
    names=list(src.glob('KeptSix*-manifest.json'))
    if len(names)!=1:raise ValueError('ambiguous interval manifest')
    record=json.loads(names[0].read_bytes());lo,hi=record['range']
    if record['roots']!=list(range(lo,hi+1)) or lo!=a.first:raise ValueError('incorrect root interval')
    raw=w/f'original-{lo}'/'sources.json';inputs=json.loads(raw.read_bytes())
    orig=w/f'original-{lo}.zip'
    files={'bound-source-manifest.json':names[0],'original-source-manifest.json':raw}
    out=w/'interval-archives';out.mkdir(exist_ok=True)
    receipts={}
    for name in ['JoinRootSupport','ProjectionDirectRange']+record['order']:
        common=name in ['JoinRootSupport','ProjectionDirectRange']
        d=w/'support' if common else obj
        f=Path('/workspace/scratch/67dd7de704d1/audit_repos/coverage')/(name+'.lean') if common else src/(name+'.lean')
        chk=d/(name+'.checked.json');data=json.loads(chk.read_bytes())
        if data['exit'] or data['source_sha256']!=sha(f) or data['object_sha256']!=sha(d/(name+'.olean')):
            raise ValueError('invalid original checker receipt '+name)
        if not common and record['source_sha256'][f.name]!=sha(f):
            raise ValueError('source deviates from original binding manifest')
        if 'sorryAx' in data['stdout'] or not data['audit'].startswith('Axiom audit passed'):raise ValueError('invalid axiom audit')
        files['source/'+f.name]=f;files['receipts/'+chk.name]=chk
        for e in [d/(name+'.log')]+[d/(name+suffix) for suffix in ['.olean','.olean.private','.olean.server']]:
            files[('receipts/' if e.suffix=='.log' else 'imports/')+e.name]=e
        receipts[name]={'source_sha256':data['source_sha256'],'object_sha256':data['object_sha256'],'axioms':data['stdout'].splitlines()}
    archive=out/f'retained-{lo}-{hi}-checked-binding.tar.xz'
    with tarfile.open(archive,'w:xz',preset=4) as tf:
        for name,f in sorted(files.items()):
            b=f.read_bytes();i=tarfile.TarInfo(name);i.mtime=0;i.size=len(b);tf.addfile(i,io.BytesIO(b))
    result={'first':lo,'last':hi,'roots':len(record['roots']),'source_commit':a.source_commit,
       'original_artifact_sha256':sha(orig),'original_source_count':len(inputs['source_sha256']),
       'input_digest_count':len(record['input_sha256']),'statement':f'Erdos132.Coverage.KeptSix{lo}To{hi}.classify',
       'kernel_version':data['lean'],'modules':receipts,'archive_sha256':sha(archive),'archive_bytes':archive.stat().st_size,
       'archived_files':{n:sha(f) for n,f in sorted(files.items())},'exit':0}
    (out/f'retained-{lo}-{hi}-checked-binding.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['statement'],result['roots'],'roots',archive.name,result['archive_sha256'],flush=True)


if __name__=='__main__':main()
