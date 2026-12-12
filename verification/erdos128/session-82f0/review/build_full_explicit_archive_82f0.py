"""Build byte-bound explicit Lean source archives with bounded scratch use.

Session sess-20261211-2255-82f0. The immutable original leaf renderer writes
one owned file at a time. Its bytes enter a deterministic tar/gzip archive;
only a newly generated, reproducible file is then removed. Existing sample
files are preserved exactly. No Lean compilation or acceptance is implied.
"""
from contextlib import contextmanager
from pathlib import Path
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import re
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
ROOT = OWNED.parents[2]
LEAF_RENDERER_SHA = 'a2bf42e22a9219750889d65a339aad53a2f242cd64d7212a74881b5484511df2'
ASSEMBLY_RENDERER_SHA = '11f9da611ad299a4668848591b5ad9f277c97232aada7b6ba9b320828dbd6666'
GRAPH_SHA = '9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af'
ASSEMBLY_PLAN_SHA = '9cc43ed418484b77c26439074cf4511dfa4d094c3d8b920e30d373b3ab05ddcd'
ARCHIVE_VERSION = 'v2'
EXISTING_SAMPLES = {
    'baseline': '6553f8d46cbb539a2c8d9f9dca9f6f8cb42534745bc0bb88b563b3b5e9e9e9e1',
    'vertices': 'b8a45a6087ae0f4693e215ac5d0a9b38e34eae9679f940108950398c9d93abb7',
}
SOURCE_PATH = re.compile(
    r'lemmas/E128Session82f0/FullExplicit/(?:Baseline|Vertices)/'
    r'(?:Cell[0-9]{4}|Branches/Group[0-9]{3}|Assembly)\.lean')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def write_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    if path.exists():
        assert path.read_bytes() == raw, 'Refuse to replace different existing manifest: ' + str(path)
    else:
        path.write_bytes(raw)
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw), 'sha256': sha(raw)}


def load_module(path, expected_sha, name):
    assert sha(path.read_bytes()) == expected_sha
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@contextmanager
def archive_writer(path):
    partial = path.with_name(path.name + '.partial')
    assert not partial.exists()
    seen = set()
    with partial.open('wb') as raw_file:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw_file, mtime=0, compresslevel=9) as compressed:
            with tarfile.open(fileobj=compressed, mode='w|', format=tarfile.USTAR_FORMAT) as archive:
                def add(name, raw):
                    assert SOURCE_PATH.fullmatch(name) and name not in seen
                    info = tarfile.TarInfo(name)
                    info.size = len(raw)
                    info.mode = 0o644
                    info.mtime = info.uid = info.gid = 0
                    info.uname = info.gname = ''
                    archive.addfile(info, io.BytesIO(raw))
                    seen.add(name)
                yield add
    if path.exists():
        assert path.read_bytes() == partial.read_bytes(), 'Refuse to replace different existing archive'
        partial.unlink()
    else:
        partial.replace(path)


def verify_archive(path, records):
    expected = {record['path']: record for record in records}
    assert len(expected) == len(records)
    seen = set()
    total = 0
    with tarfile.open(path, 'r:gz') as archive:
        for member in archive:
            assert SOURCE_PATH.fullmatch(member.name)
            assert member.isfile() and member.name in expected and member.name not in seen
            assert member.uid == member.gid == member.mtime == 0
            assert member.mode == 0o644 and member.uname == member.gname == ''
            assert not member.pax_headers
            raw = archive.extractfile(member).read()
            record = expected[member.name]
            assert member.size == len(raw) == record['bytes']
            assert sha(raw) == record['sha256'] and git_blob(raw) == record['git_blob_sha1']
            total += len(raw)
            seen.add(member.name)
    assert seen == set(expected)
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw), 'sha256': sha(raw),
            'members': len(seen), 'uncompressed_source_bytes': total,
            'all_member_path_size_sha256_and_git_blob_checks_passed': True,
            'deterministic_regular_file_metadata_checked': True}


def generate_leaves(renderer, graph, mode, archive_path):
    assignments = [('baseline', list(range(1694)))] if mode == 'full' else [
        ('baseline', [28]), ('vertices', [28])]
    records = []
    packet_bindings = {}
    original_renderer_root = renderer.ROOT
    with tempfile.TemporaryDirectory(prefix='explicit-emitter-', dir=HERE) as temporary:
        temporary_root = Path(temporary)
        renderer.ROOT = temporary_root
        try:
            with archive_writer(archive_path) as add:
                for packet_mode, indices in assignments:
                    filename, packet_sha = renderer.PACKETS[packet_mode]
                    packet_path = OWNED / 'search/full-2-5' / filename
                    raw = (packet_path.read_bytes() if packet_path.exists() else
                           gzip.decompress(Path(str(packet_path) + '.gz').read_bytes()))
                    assert sha(raw) == packet_sha
                    packet = json.loads(raw)
                    assert packet['alpha'] == '2/5' and packet['orientation'] == []
                    packet_bindings[packet_mode] = packet_sha
                    leaves = []
                    renderer.collect(packet['tree'], [], leaves)
                    assert len(leaves) == 1694
                    for index in indices:
                        node, signed_path = leaves[index]
                        data = renderer.encode(node, signed_path, graph)
                        relative = f'lemmas/E128Session82f0/FullExplicit/{packet_mode.title()}/Cell{index:04d}.lean'
                        frozen_path = ROOT / relative
                        original = frozen_path.read_bytes() if frozen_path.exists() else None
                        if original is not None:
                            assert index == 28 and sha(original) == EXISTING_SAMPLES[packet_mode]
                        # The unchanged renderer writes only to this fresh
                        # temporary root, never to the frozen sample itself.
                        record = renderer.emit(packet_mode, index, node, signed_path, data)
                        source_path = temporary_root / relative
                        raw = source_path.read_bytes()
                        assert original is None or raw == original
                        assert record['path'] == relative
                        assert sha(raw) == record['sha256'] and len(raw) == record['bytes']
                        record.update(kind='leaf', packet_mode=packet_mode, git_blob_sha1=git_blob(raw))
                        add(record['path'], raw)
                        records.append(record)
                        source_path.unlink()
                        if len(records) % 100 == 0:
                            print(json.dumps({'archived_leaf_sources': len(records), 'mode': mode}), flush=True)
        finally:
            renderer.ROOT = original_renderer_root
    archive_binding = verify_archive(archive_path, records)
    return records, packet_bindings, archive_binding


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mode', choices=['sample', 'full'], default='sample')
    args = parser.parse_args()
    renderer = load_module(HERE / 'generate_full_explicit_82f0.py', LEAF_RENDERER_SHA, 'frozen_leaf_renderer')
    graph = load_module(HERE / 'rational-squares/independent_square_review.py', GRAPH_SHA, 'frozen_graph_geometry')
    archive_path = HERE / f'full-explicit-{args.mode}-{ARCHIVE_VERSION}-leaf-sources.tar.gz'
    records, packet_bindings, archive_binding = generate_leaves(renderer, graph, args.mode, archive_path)
    leaf_manifest = {
        'session_id': 'sess-20261211-2255-82f0', 'kind': 'EXPLICIT_SOURCE_ARCHIVE_LEAF_MANIFEST',
        'mode': args.mode, 'packet_sha256': packet_bindings.get('baseline'),
        'packet_bindings': packet_bindings, 'alpha': '2/5', 'orientation': [],
        'generated_indices': list(range(1694)) if args.mode == 'full' else [28],
        'leaf_renderer_sha256': LEAF_RENDERER_SHA, 'graph_reviewer_sha256': GRAPH_SHA,
        'files': records, 'source_archive': archive_binding,
        'lean_acceptance': False, 'full_donor_proved': False, 'registered_stock_verdict': False}
    leaf_manifest_path = HERE / f'full-explicit-{args.mode}-{ARCHIVE_VERSION}-archive-leaves.json'
    leaf_manifest_binding = write_json(leaf_manifest_path, leaf_manifest)
    all_records = list(records)
    assembly_binding = None
    if args.mode == 'full':
        assembler = HERE / 'generate_full_assembly_archive_82f0.py'
        assert sha(assembler.read_bytes()) == ASSEMBLY_RENDERER_SHA
        plan_raw = (HERE / 'full-explicit-assembly-plan.json').read_bytes()
        assert sha(plan_raw) == ASSEMBLY_PLAN_SHA
        old_plan = json.loads(plan_raw)
        assert old_plan['group_count'] == 55
        expected_new = [ROOT / ('lemmas/' + group['module'].replace('.', '/') + '.lean')
                        for group in old_plan['groups']]
        expected_new.append(ROOT / 'lemmas/E128Session82f0/FullExplicit/Baseline/Assembly.lean')
        assert all(not path.exists() for path in expected_new), 'Refuse to overwrite existing assembly sources'
        assembly_path = HERE / f'full-explicit-{ARCHIVE_VERSION}-archive-assembly-plan.json'
        assert not assembly_path.exists()
        subprocess.run([sys.executable, str(assembler), '--emit', '--max-leaves', '64',
                        '--leaf-archive', str(archive_path), '--leaf-manifest', str(leaf_manifest_path),
                        '--output-plan', str(assembly_path)], check=True, cwd=ROOT)
        assembly = json.loads(assembly_path.read_bytes())
        assert assembly['leaf_count'] == 1694 and assembly['branch_count'] == 1693
        assert assembly['group_count'] == 55 and len(assembly['emitted']) == 56
        assert {ROOT / record['path'] for record in assembly['emitted']} == set(expected_new)
        assert assembly['every_leaf_exactly_once'] is True
        combined_path = HERE / f'full-explicit-full-{ARCHIVE_VERSION}-sources.tar.gz'
        with archive_writer(combined_path) as add:
            expected_leaf = {record['path']: record for record in records}
            with tarfile.open(archive_path, 'r:gz') as leaf_archive:
                for member in leaf_archive:
                    raw = leaf_archive.extractfile(member).read()
                    assert sha(raw) == expected_leaf[member.name]['sha256']
                    add(member.name, raw)
            for record in assembly['emitted']:
                raw = (ROOT / record['path']).read_bytes()
                assert sha(raw) == record['sha256'] and len(raw) == record['bytes']
                copied = dict(record, kind='assembly', git_blob_sha1=git_blob(raw))
                add(record['path'], raw)
                all_records.append(copied)
        archive_binding = verify_archive(combined_path, all_records)
        assembly_binding = {'path': str(assembly_path.relative_to(ROOT)),
                            'bytes': assembly_path.stat().st_size, 'sha256': sha(assembly_path.read_bytes())}
        # Only new assembly intermediates now present in the checked archive.
        for record in assembly['emitted']:
            path = ROOT / record['path']
            assert sha(path.read_bytes()) == record['sha256']
            path.unlink()
    for packet_mode, digest in EXISTING_SAMPLES.items():
        path = ROOT / f'lemmas/E128Session82f0/FullExplicit/{packet_mode.title()}/Cell0028.lean'
        assert sha(path.read_bytes()) == digest
    result = {
        'session_id': 'sess-20261211-2255-82f0', 'kind': 'DETERMINISTIC_EXPLICIT_LEAN_SOURCE_ARCHIVE',
        'mode': args.mode, 'alpha': '2/5', 'orientation': [], 'packet_bindings': packet_bindings,
        'builder_sha256': sha(Path(__file__).read_bytes()), 'leaf_renderer_sha256': LEAF_RENDERER_SHA,
        'assembly_renderer_sha256': ASSEMBLY_RENDERER_SHA if args.mode == 'full' else None,
        'leaf_manifest': leaf_manifest_binding, 'assembly_manifest': assembly_binding,
        'source_archive': archive_binding, 'files': all_records,
        'leaf_count': len(records), 'assembly_module_count': len(all_records) - len(records),
        'all_source_members_read_back_without_extraction': True,
        'existing_paired_sources_preserved_byte_for_byte': True,
        'lean_acceptance': False, 'full_donor_proved': False, 'registered_stock_verdict': False}
    manifest_path = HERE / f'full-explicit-{args.mode}-{ARCHIVE_VERSION}-archive-manifest.json'
    manifest_binding = write_json(manifest_path, result)
    raw = manifest_path.read_bytes()
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    compressed_path = manifest_path.with_suffix(manifest_path.suffix + '.gz')
    if compressed_path.exists():
        assert compressed_path.read_bytes() == compressed
    else:
        compressed_path.write_bytes(compressed)
    print(json.dumps({'status': 'source_archive_verified_not_lean_accepted', 'mode': args.mode,
                      'source_archive': archive_binding, 'manifest': manifest_binding,
                      'compressed_manifest_bytes': len(compressed),
                      'compressed_manifest_sha256': sha(compressed)}), flush=True)


if __name__ == '__main__':
    main()
