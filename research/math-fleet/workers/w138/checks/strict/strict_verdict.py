"""Verify an exact normalized W138 checker archive against the seven fixed source blobs."""
import argparse
import hashlib
import io
import json
import re
import zipfile
from pathlib import Path

from stock_chain import RED, INNER, ROOT, STOCK, FORMAL, MATHLIB, VERSION, blob, sha, hashes, accepted

def inspect_archive(archive, digest, source_root, manifest):
    assert __debug__
    data=archive.read_bytes()
    assert sha(data)==digest
    expected={r['path']:r for r in manifest['inputs']}
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        members=set(z.namelist()); sums=hashes(z.read('SHA256SUMS'))
        assert set(sums)|{'SHA256SUMS'}==members
        assert all(sha(z.read(f))==v for f,v in sums.items())
        assert z.read('checker.exit').strip()==b'0' and z.read('lint.exit').strip()==b'0'
        outcome=z.read('verdict.json');v=json.loads(outcome);p=v['file'];r=expected[p]
        source=(source_root/p).read_bytes()
        assert source==z.read('submission.lean')
        assert sha(source)==r['sha256'] and blob(source)==r['blob']==z.read('source.blob').decode().strip()
        assert list(hashes(z.read('proof.sha256')).values())==[sha(source)]
        assert v['verdict']=='accepted' and v['ok'] and not v['errors']
        assert 'warning:' not in v['log'].lower()
        pid=Path(p).stem
        if p.startswith('reductions/'):
            assert pid==INNER
            arity,target=2,RED+'.H2'
        else:
            arity,target=0,pid
        assert accepted(v,target,arity)==[]
        revisions=z.read('revisions.txt').decode().splitlines()
        assert revisions==[manifest['canonical'],FORMAL,MATHLIB,'96ee064acd074d4cc0c037a0d09c3c7fb60b0c63']
        assert VERSION in z.read('lean-version.txt').decode()
        prereqs=([INNER,RED] if pid.startswith(INNER+'.') else [RED])
        assert {f for f in members if f.startswith('prerequisites/')}=={'prerequisites/'+d+'.lean' for d in prereqs}
        canonical=hashes(z.read('canonical-inputs.sha256')); assert canonical['tools/check.sh']==STOCK
        all_ancestors={entry['path']:entry for entry in manifest['inputs'] if entry['origin']=='upstream'}
        native={line.split()[3]:line.split()[2] for line in z.read('ancestor-blobs.txt').decode().splitlines()}
        assert native=={k:v['blob'] for k,v in all_ancestors.items()}
        assert all(canonical[k]==info['sha256'] for k,info in all_ancestors.items())
        for d in prereqs:
            name='reductions/'+d+'.lean'
            assert z.read('prerequisites/'+d+'.lean')==(source_root/name).read_bytes()
            assert sha(z.read('prerequisites/'+d+'.lean'))==expected[name]['sha256']
        return dict(file=p,problem=pid,canonical_theorem=v['target'],canonical_base=revisions[0],worker_commit=revisions[3],
             source_blob=r['blob'],source_sha256=r['sha256'],verdict='accepted',checker_exit=0,warning_count=0,verdict_sha256=sha(outcome),
             archive_sha256=digest,command=z.read('command.txt').decode().strip(),lean=z.read('lean-version.txt').decode().strip(),
             formal=FORMAL,mathlib=MATHLIB,axioms=['propext','Classical.choice','Quot.sound'],
             requires={('reductions/'+d+'.lean'):expected['reductions/'+d+'.lean']['blob'] for d in prereqs},run=47511091390)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('archive',type=Path);p.add_argument('sha256');p.add_argument('source_root',type=Path);p.add_argument('manifest',type=Path)
    args=p.parse_args()
    print(json.dumps(inspect_archive(args.archive,args.sha256,args.source_root,json.loads(args.manifest.read_bytes())),indent=2))
