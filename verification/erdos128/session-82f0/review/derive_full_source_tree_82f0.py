"""Independent read-only Git tree oracle for the complete archived sources.

Session sess-20261211-2255-82f0. This script writes only its review report;
it does not write Git objects, refs, the index, or tracked source files.
It preserves every base entry, permits only exact pre-existing generated
files, and derives tree hashes from Git's binary format.
"""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = '8760d5b203650dc2c82b91daa45cc6aacd47cc30'
MANIFEST_SHA = '71b8e02b1a44cbbcf53be12d2c6edf6943a8e1cf0616633aa7108a8cc1620cbe'
MANIFEST_GZIP_SHA = '9d699fee59d479d00b223c65ec68056091518b0daf653f8e0d6b2de4b54a0339'
ARCHIVE_SHA = '92dd5c7a7e3163b1038fcecc20199105233b0be592fdcb71f2ce33f6e9acb5e6'
SOURCE_NAME = re.compile(
    r'lemmas/E128Session82f0/FullExplicit/Baseline/'
    r'(?:Cell[0-9]{4}|Branches/Group[0-9]{3}|Assembly)\.lean')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def object_id(kind, raw):
    return hashlib.sha1(kind.encode() + b' ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def read_git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def directory():
    return {'entries': {}, 'original_oid': None}


def parent_of(tree, components):
    node = tree
    for name in components:
        if name not in node['entries']:
            node['entries'][name] = {'mode': '40000', 'tree': directory()}
        entry = node['entries'][name]
        assert entry['mode'] == '40000' and 'tree' in entry
        node = entry['tree']
    return node


def hash_tree(tree, check_original=False):
    raw = bytearray()
    ordered = sorted(tree['entries'].items(),
                     key=lambda pair: pair[0] + (b'/' if pair[1]['mode'] == '40000' else b''))
    for name, entry in ordered:
        assert name and b'/' not in name and b'\0' not in name
        mode = entry['mode']
        oid = hash_tree(entry['tree'], check_original) if mode == '40000' else entry['oid']
        raw.extend(mode.encode() + b' ' + name + b'\0' + bytes.fromhex(oid))
    result = object_id('tree', bytes(raw))
    if check_original:
        assert tree['original_oid'] == result
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--base', default=BASE)
    args = parser.parse_args()
    assert args.base == BASE, 'This reviewed oracle is for one immutable source base'
    assert read_git('rev-parse', '--verify', BASE + '^{commit}').decode().strip() == BASE
    base_tree = read_git('rev-parse', BASE + '^{tree}').decode().strip()
    listing = read_git('ls-tree', '-r', '-t', '-z', BASE)
    tree = directory()
    tree['original_oid'] = base_tree
    original_files = 0
    original_trees = 1
    for record in listing.split(b'\0'):
        if not record:
            continue
        metadata, path = record.split(b'\t', 1)
        mode, kind, oid = metadata.split(b' ')
        parts = path.split(b'/')
        assert all(part and part not in (b'.', b'..') for part in parts)
        parent = parent_of(tree, parts[:-1])
        if kind == b'tree':
            assert mode == b'040000'
            if parts[-1] not in parent['entries']:
                parent['entries'][parts[-1]] = {'mode': '40000', 'tree': directory()}
            child = parent['entries'][parts[-1]]
            assert child['mode'] == '40000' and child['tree']['original_oid'] is None
            child['tree']['original_oid'] = oid.decode()
            original_trees += 1
        else:
            assert kind in (b'blob', b'commit') and mode in (b'100644', b'100755', b'120000', b'160000')
            assert parts[-1] not in parent['entries']
            parent['entries'][parts[-1]] = {'mode': mode.decode(), 'oid': oid.decode()}
            original_files += 1
    assert hash_tree(tree, check_original=True) == base_tree
    manifest_path = HERE / 'full-explicit-full-v2-archive-manifest.json.gz'
    compressed = manifest_path.read_bytes()
    assert sha(compressed) == MANIFEST_GZIP_SHA
    manifest_raw = gzip.decompress(compressed)
    assert sha(manifest_raw) == MANIFEST_SHA
    manifest = json.loads(manifest_raw)
    assert manifest['mode'] == 'full' and manifest['leaf_count'] == 1694
    assert manifest['assembly_module_count'] == 56 and len(manifest['files']) == 1750
    expected = {record['path']: record for record in manifest['files']}
    assert len(expected) == 1750 and all(SOURCE_NAME.fullmatch(name) for name in expected)
    archive_path = ROOT / manifest['source_archive']['path']
    assert sha(archive_path.read_bytes()) == ARCHIVE_SHA == manifest['source_archive']['sha256']
    seen = set()
    additions = 0
    identical = []
    with tarfile.open(archive_path, 'r:gz') as archive:
        for member in archive:
            assert member.isfile() and member.name in expected and member.name not in seen
            assert member.uid == member.gid == member.mtime == 0
            assert member.mode == 0o644 and member.uname == member.gname == ''
            assert not member.pax_headers
            raw = archive.extractfile(member).read()
            record = expected[member.name]
            oid = object_id('blob', raw)
            assert len(raw) == record['bytes'] and sha(raw) == record['sha256']
            assert oid == record['git_blob_sha1']
            parts = member.name.encode().split(b'/')
            parent = parent_of(tree, parts[:-1])
            entry = {'mode': '100644', 'oid': oid}
            if parts[-1] in parent['entries']:
                assert parent['entries'][parts[-1]] == entry, 'An existing source path differs'
                identical.append(member.name)
            else:
                parent['entries'][parts[-1]] = entry
                additions += 1
            seen.add(member.name)
    assert seen == set(expected)
    derived_tree = hash_tree(tree)
    result = {
        'session_id': 'sess-20261211-2255-82f0', 'kind': 'INDEPENDENT_READ_ONLY_FULL_SOURCE_GIT_TREE_ORACLE',
        'source_base': BASE, 'source_base_tree': base_tree,
        'base_tree_reconstructed_exactly_including_all_modes_and_subtrees': True,
        'base_file_or_gitlink_entries': original_files, 'base_tree_entries': original_trees,
        'original_base_listing_sha256': sha(listing),
        'source_archive_sha256': ARCHIVE_SHA, 'source_manifest_sha256': MANIFEST_SHA,
        'source_manifest_gzip_sha256': MANIFEST_GZIP_SHA,
        'generated_members': len(seen), 'new_regular_source_files': additions,
        'identical_existing_generated_paths': sorted(identical),
        'all_other_base_entries_preserved': True,
        'expected_derived_tree': derived_tree,
        'script_sha256': sha(Path(__file__).read_bytes()),
        'git_objects_refs_or_index_written': False,
        'tracked_source_files_modified': False,
        'writes_only_its_review_report': True,
        'derived_commit_created_or_remote': False,
        'lean_acceptance': False, 'registered_stock_verdict': False}
    output = HERE / 'full-explicit-derived-tree-oracle.json'
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'expected_derived_tree': derived_tree, 'base_files': original_files,
                      'new_sources': additions, 'identical_existing_sources': identical,
                      'report_sha256': sha(output.read_bytes()), 'report_bytes': output.stat().st_size}), flush=True)


if __name__ == '__main__':
    main()
