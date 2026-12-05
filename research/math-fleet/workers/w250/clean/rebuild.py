"""Recreate the one-file submission tree on an existing upstream Git object database."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

def build(repo, proof, manifest, canonical_commit):
    record=json.loads(manifest.read_bytes())
    parent=record['base']
    target=record['path']
    data=proof.read_bytes()
    assert hashlib.sha256(data).hexdigest()==record['source_sha256'] and len(data)==record['bytes']
    with tempfile.TemporaryDirectory() as staging:
        env=dict(os.environ,GIT_INDEX_FILE=str(Path(staging)/'index'))
        def git(*args,stdin=None):
            return subprocess.check_output(['git','-C',str(repo),*args],env=env,input=stdin).decode().strip()
        assert git('rev-parse',parent+'^{commit}')==parent
        assert not git('ls-tree',parent,'--',target)
        blob=git('hash-object','-w','--stdin',stdin=data)
        assert blob==record['source_blob']
        git('read-tree',parent)
        git('update-index','--add','--cacheinfo','100644,'+blob+','+target)
        tree=git('write-tree','--missing-ok')
        assert tree==record['tree']
        buf=canonical_commit.read_bytes()
        assert buf.startswith(('tree '+tree+'\nparent '+parent+'\n').encode())
        commit=git('hash-object','-w','-t','commit','--stdin',stdin=buf)
        assert commit==record['commit']
        assert git('diff-tree','--no-commit-id','--name-status','-r',parent,commit)=='A\t'+target
        return commit
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['repo','proof','manifest','canonical_commit']:
        p.add_argument(name,type=Path)
    args=p.parse_args()
    print(build(args.repo,args.proof,args.manifest,args.canonical_commit))
