"""Rebuild the exact clean fork commit from its reachable base and named PR head."""
import base64
import json
from pathlib import Path
import subprocess
import sys

OLD = '8afef55b0ace2769886d542934cc06bd4feaa49a'
REDUCTION = 'reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.lean'
PROOF = 'proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean'
PARENT_BLOB = '29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f'
HERE = Path(__file__).resolve().parent


def git(repo, *args, data=None):
    return subprocess.check_output(['git', '-C', str(repo), *args], input=data)


def tree_entries(repo, tree):
    entries = {}
    raw = git(repo, 'ls-tree', '-z', tree)
    for line in raw.rstrip(b'\0').split(b'\0'):
        header, name = line.split(b'\t', 1)
        entries[name] = header
    return entries


def write_tree(repo, entries):
    raw = b''.join(header+b'\t'+name+b'\0' for name,header in entries.items())
    return git(repo, 'mktree', '-z', '--missing', data=raw).decode().strip()


def restore(repo, pins, worker, payload, oldref='refs/pull/226118/head'):
    base = pins['base']
    assert git(repo, 'rev-parse', 'HEAD').decode().strip() == base
    assert pins['mode'] == 'extend_existing_pr'
    # Fetch a reachable, named ref. The clean submission SHA is never requested remotely.
    git(repo,'-c','protocol.version=2','fetch','--no-tags','--depth=1','--filter=blob:none','origin',oldref)
    assert git(repo,'rev-parse','FETCH_HEAD').decode().strip() == OLD
    assert git(repo,'rev-parse',OLD+':'+REDUCTION).decode().strip() == PARENT_BLOB
    # The named PR's tree authenticates these bytes without a raw-blob network request.
    parent = payload.with_name('reduction.lean').read_bytes()
    proof = (worker / pins['worker_source']).read_bytes()
    root = tree_entries(repo, base)
    for path, source, expected in [(REDUCTION,parent,PARENT_BLOB),(PROOF,proof,pins['proof_blob'])]:
        blob = git(repo,'hash-object','-w','--stdin',data=source).decode().strip()
        assert blob == expected
        folder, name = path.split('/')
        entries = tree_entries(repo,base+':'+folder)
        assert name.encode() not in entries
        entries[name.encode()] = b'100644 blob '+blob.encode()
        tree = write_tree(repo,entries)
        assert root[folder.encode()].startswith(b'040000 tree ')
        root[folder.encode()] = b'040000 tree '+tree.encode()
    assert write_tree(repo,root) == pins['tree']
    commit = base64.b64decode(payload.read_bytes().strip(),validate=True)
    header = commit.split(b'\n\n',1)[0].splitlines()
    assert header[:3] == [b'tree '+pins['tree'].encode(),b'parent '+base.encode(),b'parent '+OLD.encode()]
    head = git(repo,'hash-object','-w','-t','commit','--stdin',data=commit).decode().strip()
    assert head == pins['head']
    git(repo,'-c','advice.detachedHead=false','checkout','--detach',head)
    assert git(repo,'rev-parse','HEAD').decode().strip() == head
    assert git(repo,'status','--porcelain') == b''
    print('Rebuilt exact clean commit '+head+' with tree '+pins['tree'],flush=True)


if __name__ == '__main__':
    config = HERE / 'inputs.json'
    restore(Path.cwd()/'canonical', json.loads(config.read_bytes()), HERE.parent, HERE/'commit.txt')
