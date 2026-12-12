#!/usr/bin/env python3
"""Safely shrink only this session's reproducible public upstream object cache."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/d368ce056f59/upstream')
HERE = Path('/workspace/scratch/d368ce056f59/lean-runtime/upstream-partial-f2f3')
GIT = ROOT / '.git'
PACKS = GIT / 'objects/pack'
OLD = 'pack-1519891d68ea48462cbf4cfcfba4ab76622c85af'
EXPECTED_HEAD = '53bf711a4b57effd9b55e65033a669350c8a3fb5'
CANONICAL_R1 = '10c01c7ff558c9e08596993653aaa0a764ad4189'
RECEIPT = HERE / 'receipt.json'
ENV = dict(os.environ)
for name in ('GIT_DIR', 'GIT_WORK_TREE', 'GIT_COMMON_DIR', 'GIT_OBJECT_DIRECTORY',
             'GIT_ALTERNATE_OBJECT_DIRECTORIES'):
    ENV.pop(name, None)
ENV['GIT_NO_LAZY_FETCH'] = '1'
ENV['GIT_TERMINAL_PROMPT'] = '0'


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run(args, *, data=None, cwd=ROOT, stdout=None, record=None):
    before = time.time()
    result = subprocess.run(args, input=data, cwd=cwd, env=ENV,
                            stdout=stdout or subprocess.PIPE, stderr=subprocess.PIPE)
    rec = {'command': args, 'cwd': str(cwd), 'exit_code': result.returncode,
           'seconds': round(time.time() - before, 3),
           'stderr': result.stderr.decode('utf-8', errors='replace')}
    if stdout is None:
        rec['stdout_sha256'] = sha256(result.stdout)
        if len(result.stdout) < 6000:
            rec['stdout'] = result.stdout.decode('utf-8', errors='replace')
    if record is not None:
        record.append(rec)
    if result.returncode:
        raise RuntimeError(json.dumps(rec, indent=2))
    return result.stdout


def git(args, **kwargs):
    return run(['git', *args], **kwargs)


def save(state):
    tmp = HERE / 'receipt.tmp.json'
    tmp.write_text(json.dumps(state, indent=2) + '\n')
    tmp.replace(RECEIPT)


def refs():
    raw = git(['for-each-ref', '--format=%(refname) %(objectname) %(symref)'])
    result = []
    for line in raw.decode().splitlines():
        p = line.split(' ', 2)
        result.append({'ref': p[0], 'sha': p[1], 'symref': p[2] if len(p) > 2 else ''})
    return result


def blob_bytes(oid, *, directory=None):
    args = ['cat-file', 'blob', oid]
    if directory is not None:
        args = ['--git-dir=' + str(directory), *args]
    return git(args)


def check_retained(state, *, directory):
    for rec in state['retained_blobs']:
        b = blob_bytes(rec['oid'], directory=directory)
        assert len(b) == rec['bytes'] and sha256(b) == rec['sha256'], rec['oid']
    for rec in state['materialized']:
        p = ROOT / rec['path']
        b = os.fsencode(os.readlink(p)) if rec['mode'] == '120000' else p.read_bytes()
        assert sha256(b) == rec['sha256'], rec['path']


def prepare():
    HERE.mkdir(parents=True, exist_ok=True)
    assert ROOT.resolve() == ROOT and GIT.is_dir()
    assert git(['rev-parse', 'HEAD']).decode().strip() == EXPECTED_HEAD
    assert not git(['status', '--porcelain=v1']).strip()
    existing = sorted(p.name for p in PACKS.iterdir())
    assert existing == sorted(OLD + suffix for suffix in ('.idx', '.pack', '.rev')), existing
    assert not (GIT / 'objects/info/alternates').exists()
    state = {'session': 'sess-20261211-2242-f2f3', 'phase': 'PREPARING',
             'repository': str(ROOT), 'head': EXPECTED_HEAD,
             'refs': refs(), 'canonical_r1': CANONICAL_R1, 'commands': [],
             'old_pack_files': [{'name': p.name, 'bytes': p.stat().st_size}
                                for p in sorted(PACKS.iterdir())]}
    state['free_bytes_before'] = shutil.disk_usage(ROOT).free
    state['config_before'] = (GIT / 'config').read_text()
    state['shallow_sha256'] = sha256((GIT / 'shallow').read_bytes())
    state['head_tree_listing_sha256'] = sha256(git(['ls-tree', '-rz', 'HEAD']))
    materialized = []
    keep = {CANONICAL_R1}
    for entry in git(['ls-files', '-s', '-z']).split(b'\0'):
        if not entry:
            continue
        meta, path = entry.split(b'\t', 1)
        mode, oid, stage = meta.decode().split()
        path = os.fsdecode(path)
        assert stage == '0'
        p = ROOT / path
        if p.is_file() or p.is_symlink():
            b = os.fsencode(os.readlink(p)) if mode == '120000' else p.read_bytes()
            # The clean working tree must have literal retained bytes, without
            # relying on any smudge or clean filter during restoration.
            assert hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest() == oid, path
            materialized.append({'path': path, 'mode': mode, 'oid': oid,
                                 'bytes': len(b), 'sha256': sha256(b)})
            keep.add(oid)
    for entry in git(['ls-tree', '-rz', 'HEAD', '--', 'tools', 'data/catalog']).split(b'\0'):
        if entry:
            meta, _ = entry.split(b'\t', 1)
            _, kind, oid = meta.decode().split()
            if kind == 'blob':
                keep.add(oid)
    state['materialized'] = materialized
    state['retained_blobs'] = []
    for oid in sorted(keep):
        b = blob_bytes(oid)
        state['retained_blobs'].append({'oid': oid, 'bytes': len(b), 'sha256': sha256(b)})
    reachable = git(['rev-list', '--objects', '--all', '--filter=blob:none'])
    state['retained_nonblob_objects'] = sorted(line.split()[0].decode() for line in reachable.splitlines())
    types = git(['cat-file', '--batch-check=%(objectname) %(objecttype)'],
                data=('\n'.join(state['retained_nonblob_objects'])+'\n').encode()).decode().splitlines()
    assert all(line.split()[1] in ('commit', 'tree', 'tag') for line in types), types
    state['nonblob_types'] = types
    save(state)
    built = []
    for label, args, data in (
        ('commit-tree', ['pack-objects', '--stdout', '--revs', '--all', '--filter=blob:none',
                         '--no-reuse-delta', '--threads=1'], b''),
        ('retained-blob', ['pack-objects', '--stdout', '--no-reuse-delta', '--threads=1'],
                          ('\n'.join(sorted(keep))+'\n').encode()),
    ):
        pack = HERE / (label + '.pack')
        with pack.open('wb') as output:
            git(args, data=data, stdout=output, record=state['commands'])
        checksum = git(['index-pack', '--strict', str(pack)], record=state['commands']).decode().strip()
        stem = 'pack-' + checksum
        newpack = HERE / (stem + '.pack')
        newidx = HERE / (stem + '.idx')
        pack.replace(newpack)
        pack.with_suffix('.idx').replace(newidx)
        # index-pack may also write a reverse index depending on configuration.
        if pack.with_suffix('.rev').exists():
            pack.with_suffix('.rev').replace(HERE / (stem + '.rev'))
        git(['verify-pack', '-s', str(newidx)], record=state['commands'])
        built.append({'stem': stem, 'label': label,
                      'pack_bytes': newpack.stat().st_size,
                      'pack_sha256': sha256(newpack.read_bytes()),
                      'idx_bytes': newidx.stat().st_size,
                      'idx_sha256': sha256(newidx.read_bytes())})
    state['new_packs'] = built
    candidate = HERE / 'validation.git'
    git(['init', '--bare', str(candidate)], record=state['commands'])
    for key, value in [('core.repositoryformatversion', '1'),
                       ('extensions.partialClone', 'origin'),
                       ('remote.origin.url', 'https://github.com/lefttosolve2/open-math-agents.git'),
                       ('remote.origin.promisor', 'true'),
                       ('remote.origin.partialclonefilter', 'blob:none')]:
        git(['--git-dir='+str(candidate), 'config', key, value], record=state['commands'])
    shutil.copyfile(GIT / 'shallow', candidate / 'shallow')
    for pack in built:
        for suffix in ('.pack', '.idx'):
            os.link(HERE / (pack['stem']+suffix), candidate/'objects/pack'/(pack['stem']+suffix))
        (candidate/'objects/pack'/(pack['stem']+'.promisor')).touch()
    for ref in state['refs']:
        if ref['symref']:
            git(['--git-dir='+str(candidate), 'symbolic-ref', ref['ref'], ref['symref']], record=state['commands'])
        else:
            git(['--git-dir='+str(candidate), 'update-ref', ref['ref'], ref['sha']], record=state['commands'])
    git(['--git-dir='+str(candidate), 'symbolic-ref', 'HEAD', 'refs/heads/main'], record=state['commands'])
    git(['--git-dir='+str(candidate), 'fsck', '--full', '--strict', '--no-reflogs'], record=state['commands'])
    new_objects = git(['--git-dir='+str(candidate), 'rev-list', '--objects', '--all',
                       '--filter=blob:none', '--missing=print'], record=state['commands'])
    assert sorted(line.split()[0].decode() for line in new_objects.splitlines()) == state['retained_nonblob_objects']
    assert sha256(git(['--git-dir='+str(candidate), 'ls-tree', '-rz', 'HEAD'])) == state['head_tree_listing_sha256']
    check_retained(state, directory=candidate)
    state['phase'] = 'VALIDATED_READY_TO_INSTALL'
    state['validation_no_old_pack_or_alternates'] = True
    state['validated_materialized_files'] = len(materialized)
    state['validated_retained_blobs'] = len(keep)
    state['free_bytes_after_prepare'] = shutil.disk_usage(ROOT).free
    save(state)
    print(json.dumps({k: state[k] for k in ['phase','validated_materialized_files',
          'validated_retained_blobs','new_packs','free_bytes_after_prepare']}, indent=2))


def install():
    state = json.loads(RECEIPT.read_text())
    assert state['phase'] == 'VALIDATED_READY_TO_INSTALL'
    assert git(['rev-parse', 'HEAD']).decode().strip() == EXPECTED_HEAD
    assert refs() == state['refs']
    assert not git(['status', '--porcelain=v1']).strip()
    assert sha256((GIT/'shallow').read_bytes()) == state['shallow_sha256']
    check_retained(state, directory=GIT)
    quarantine = HERE / 'old-pack-quarantine'
    quarantine.mkdir()
    moved = []
    new_files = []
    try:
        for pack in state['new_packs']:
            assert sha256((HERE/(pack['stem']+'.pack')).read_bytes()) == pack['pack_sha256']
            for suffix in ('.pack', '.idx'):
                destination = PACKS/(pack['stem']+suffix)
                os.link(HERE/(pack['stem']+suffix), destination)
                new_files.append(destination)
            marker = PACKS/(pack['stem']+'.promisor')
            marker.touch()
            new_files.append(marker)
        for key, value in [('core.repositoryformatversion','1'),
                           ('extensions.partialClone','origin'),
                           ('remote.origin.promisor','true'),
                           ('remote.origin.partialclonefilter','blob:none')]:
            git(['config',key,value],record=state['commands'])
        for suffix in ('.pack','.idx','.rev'):
            old = PACKS/(OLD+suffix)
            assert old.stat().st_size == next(x['bytes'] for x in state['old_pack_files'] if x['name'] == old.name)
            destination = quarantine/old.name
            old.rename(destination)
            moved.append((old,destination))
        git(['fsck','--full','--strict','--no-reflogs'],record=state['commands'])
        assert git(['rev-parse','HEAD']).decode().strip() == EXPECTED_HEAD
        assert refs() == state['refs']
        assert sha256(git(['ls-tree','-rz','HEAD'])) == state['head_tree_listing_sha256']
        assert not git(['status','--porcelain=v1']).strip()
        check_retained(state,directory=GIT)
        state['phase'] = 'LIVE_PARTIAL_CLONE_VALIDATED_OLD_PACK_QUARANTINED'
        save(state)
    except Exception:
        for old,destination in reversed(moved):
            destination.rename(old)
        (GIT/'config').write_text(state['config_before'])
        for p in reversed(new_files):
            p.unlink(missing_ok=True)
        state['phase'] = 'INSTALL_FAILED_ROLLED_BACK'
        save(state)
        raise
    # Only the exact old pack triplet is removed, after a successful live check.
    for old,destination in moved:
        assert old.name.startswith(OLD) and destination.parent == quarantine
        destination.unlink()
    quarantine.rmdir()
    state['phase'] = 'COMPLETE'
    state['old_pack_bytes_removed'] = sum(x['bytes'] for x in state['old_pack_files'])
    state['free_bytes_after'] = shutil.disk_usage(ROOT).free
    state['net_free_bytes_increase'] = state['free_bytes_after'] - state['free_bytes_before']
    save(state)
    print(json.dumps({k:state[k] for k in ['phase','old_pack_bytes_removed',
          'free_bytes_before','free_bytes_after','net_free_bytes_increase']},indent=2))


if __name__ == '__main__':
    assert len(sys.argv) == 2 and sys.argv[1] in ('prepare','install')
    {'prepare':prepare,'install':install}[sys.argv[1]]()
