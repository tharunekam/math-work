"""Construct a clean two-commit stack, one official submission per commit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def git(repo, *args, data=None):
    return subprocess.check_output(['git', '-C', str(repo), *args], input=data)


def update_tree(repo, tree, key, entry):
    rows = {}
    for row in git(repo, 'ls-tree', '-z', tree).split(b'\0'):
        if row:
            meta, name = row.split(b'\t', 1)
            rows[name] = meta
    rows[key.encode()] = entry
    return git(repo, 'mktree', '-z', '--missing', data=b''.join(
        v + b'\t' + k + b'\0' for k, v in rows.items())).strip()


def build(repo, base, orig, dest, pins):
    ref = 'refs/heads/batch/erdos1052-repeated53-twenty'
    commit = base
    records = []
    for kind in ['reductions','proofs']:
        [p] = (orig / kind).glob('*.lean')
        path = p.relative_to(orig).as_posix()
        content = p.read_bytes()
        sha256 = hashlib.sha256(content).hexdigest()
        if sha256 != pins[kind] or git(repo, 'ls-tree', base, '--', path):
            raise ValueError(f'Unexpected source or existing canonical path: {path}')
        oid = git(repo, 'hash-object', '-w', '--stdin', data=content).strip()
        sub = update_tree(repo, commit+':'+kind, p.name, b'100644 blob ' + oid)
        tree = update_tree(repo, commit, kind, b'040000 tree ' + sub).decode()
        parent = commit
        subject = ('Reduce the repeated-53 branch to its surviving dyadic levels' if kind == 'reductions'
                   else 'Prove twenty dyadic exclusions for a unique repeated odd prime 53')
        metadata = (f'tree {tree}\nparent {parent}\nauthor tharunekam <tharunekam@users.noreply.github.com> 1796469630 +0000\n'
                    f'committer tharunekam <tharunekam@users.noreply.github.com> 1796469630 +0000\n\n{subject}\n')
        commit = git(repo,'hash-object','-w','-t','commit','--stdin',data=metadata.encode()).decode().strip()
        assert git(repo,'diff','--no-renames','--name-status',parent,commit).decode().rstrip() == 'A\t'+path
        records.append(dict(path=path, blob=oid.decode(), sha256=sha256, bytes=len(content), commit=commit, parent=parent,tree=tree))
    old = subprocess.run(['git','-C',str(repo),'rev-parse','--verify','--quiet',ref],capture_output=True).stdout.decode().strip()
    git(repo,'update-ref',ref,commit,old or '0'*40)
    archive = (dest/'clean.bundle').resolve()
    git(repo,'bundle','create',str(archive),ref,'^'+base)
    git(repo,'bundle','verify',str(archive))
    assert git(repo,'bundle','list-heads',str(archive)).decode().strip() == commit+' '+ref
    packet=dict(base=base,head=commit,ref=ref,bundle_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),sources=records,
      formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',checker_tools={k:git(repo,'rev-parse',base+':'+k).decode().strip() for k in ['tools/check.sh','tools/proof_checkout.py','tools/lint.py','tools/oma_stage.lean','data/catalog.json']})
    (dest/'request.json').write_text(json.dumps(packet,indent=2)+'\n')
    return packet


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path);p.add_argument('base');p.add_argument('sources',type=Path);p.add_argument('output',type=Path)
    p.add_argument('reduction_sha256');p.add_argument('proof_sha256');a=p.parse_args()
    result=build(a.repo,a.base,a.sources,a.output,{'reductions':a.reduction_sha256,'proofs':a.proof_sha256})
    print(json.dumps(result,indent=2))
