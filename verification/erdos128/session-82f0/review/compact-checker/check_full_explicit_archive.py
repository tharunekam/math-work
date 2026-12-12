"""Independent source/transport review of the completed explicit D1 archive.

Read only: no archive extraction, source generation, Lean invocation, or Git
operation. The JSON report is not a kernel acceptance receipt.
"""
from pathlib import Path
from fractions import Fraction
import gzip
import hashlib
import importlib.util
import io
import json
import re
import sys
import tarfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
OWNED = REVIEW.parent
ROOT = OWNED.parents[2]
PREFIX = 'E128Session82f0.FullExplicit.Baseline'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, separators=(',', ':')).encode()


def read_raw(path):
    return path.read_bytes() if path.exists() else gzip.decompress(
        Path(str(path) + '.gz').read_bytes())


def bound_json(path, digest):
    raw = read_raw(path)
    assert sha(raw) == digest, str(path)
    return json.loads(raw)


def path_system(path):
    value = 'd1BaseSystem'
    for mask, sign in path:
        assert sign in (-1, 1)
        normal = f'(maskNormal {mask})' if sign > 0 else f'(fun i => -maskNormal {mask} i)'
        beta = '20' if sign > 0 else '(-20)'
        value = f'({value}.append {normal} {beta})'
    return value


def signed(value):
    return str(value) if value >= 0 else f'({value})'


def tab(values):
    return 'tab [' + ', '.join(map(str, values)) + ']'


def main():
    manifest_path = REVIEW / 'full-explicit-full-v2-archive-manifest.json'
    manifest = bound_json(manifest_path, '71b8e02b1a44cbbcf53be12d2c6edf6943a8e1cf0616633aa7108a8cc1620cbe')
    assert manifest['mode'] == 'full' and manifest['alpha'] == '2/5' and manifest['orientation'] == []
    assert manifest['lean_acceptance'] is False and manifest['full_donor_proved'] is False
    assert manifest['registered_stock_verdict'] is False
    packet_path = OWNED / 'search/full-2-5/full-2-5-compressed.json'
    packet = bound_json(packet_path, '41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943')
    assert packet['alpha'] == '2/5' and packet['orientation'] == []
    nodes, leaves = [], []

    def visit(raw, path):
        index = len(nodes)
        item = {'id': index, 'path': path, 'raw': raw}
        nodes.append(item)
        if raw[0] == 'q':
            item.update(leaf=len(leaves), count=1)
            leaves.append(item)
        else:
            assert raw[0] == 'b' and len(raw) == 5
            assert len(raw[1]) == 13 and all(x in (0, 1) for x in raw[1])
            assert Fraction(raw[2]) == Fraction(1, 2)
            mask = sum(int(x) << i for i, x in enumerate(raw[1]))
            left = visit(raw[3], path + [[mask, 1]])
            right = visit(raw[4], path + [[mask, -1]])
            item.update(mask=mask, left=left, right=right,
                        count=nodes[left]['count'] + nodes[right]['count'])
        return index

    visit(packet['tree'], [])
    assert len(nodes) == 3387 and len(leaves) == 1694
    groups = []

    def partition(index):
        if nodes[index]['count'] <= 64:
            groups.append(index)
        else:
            partition(nodes[index]['left'])
            partition(nodes[index]['right'])

    partition(0)
    assert len(groups) == 55
    original_plan = bound_json(REVIEW / 'full-explicit-assembly-plan.json',
        '9cc43ed418484b77c26439074cf4511dfa4d094c3d8b920e30d373b3ab05ddcd')
    plan = bound_json(ROOT / manifest['assembly_manifest']['path'],
        manifest['assembly_manifest']['sha256'])
    assert plan['groups'] == original_plan['groups']
    assert [g['root_node'] for g in plan['groups']] == groups
    assert [i for g in plan['groups'] for i in g['leaf_ids']] == list(range(1694))
    leaf_manifest = bound_json(ROOT / manifest['leaf_manifest']['path'],
        manifest['leaf_manifest']['sha256'])
    assert leaf_manifest['files'] == manifest['files'][:1694]
    assert leaf_manifest['generated_indices'] == list(range(1694))
    files = manifest['files']
    assert len(files) == 1750 and manifest['assembly_module_count'] == 56
    assert all(r['kind'] == 'leaf' for r in files[:1694])
    assert all(r['kind'] == 'assembly' for r in files[1694:])
    for record, emitted in zip(files[1694:], plan['emitted']):
        assert all(record[key] == value for key, value in emitted.items())

    graph_path = REVIEW / 'rational-squares/independent_square_review.py'
    assert sha(graph_path.read_bytes()) == '9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af'
    spec = importlib.util.spec_from_file_location('archive_review_graph', graph_path)
    graph = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(graph)
    base_rows = [([-x for x in graph.bits(mask)], -16) for mask in graph.MAXIMAL]
    base_rows.append(([int(v in graph.HEAVY) for v in graph.LABELS], 20))
    assert len(base_rows) == 21
    expected = {r['path']: r for r in files}
    assert len(expected) == 1750
    archive_path = ROOT / manifest['source_archive']['path']
    archive_raw = archive_path.read_bytes()
    assert len(archive_raw) == 1787950
    assert sha(archive_raw) == '92dd5c7a7e3163b1038fcecc20199105233b0be592fdcb71f2ce33f6e9acb5e6'
    assert archive_raw[:4] == b'\x1f\x8b\x08\x00' and archive_raw[4:8] == b'\0' * 4
    all_branches, seen, attestations = [], [], []
    source_bytes = 0
    maximum_bytes = 0

    def branch_ref(index, boundaries):
        if index in boundaries:
            return boundaries[index]
        node = nodes[index]
        return (f'{PREFIX}.Cell{node["leaf"]:04d}.sound' if 'leaf' in node else
                f'branch{index:04d}')

    def expected_branches(index, boundaries):
        if index in boundaries or 'leaf' in nodes[index]:
            return []
        node = nodes[index]
        return (expected_branches(node['left'], boundaries) +
                expected_branches(node['right'], boundaries) + [index])

    with tarfile.open(fileobj=io.BytesIO(archive_raw), mode='r:gz') as archive:
        for member in archive:
            assert member.name in expected and member.name not in seen
            assert member.isfile() and not member.pax_headers
            assert member.uid == member.gid == member.mtime == 0
            assert member.mode == 0o644 and member.uname == member.gname == ''
            record = expected[member.name]
            raw = archive.extractfile(member).read()
            assert len(raw) == member.size == record['bytes']
            assert sha(raw) == record['sha256'] and blob(raw) == record['git_blob_sha1']
            text = raw.decode('utf-8')
            module = record['module']
            assert f'namespace {module}\n' in text and f'end {module}' in text
            assert 'W9061604/W160/W17/@AmfixXx/@sanchan' in text
            code = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
            assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|elab|macro|syntax)\b', code)
            if record['kind'] == 'leaf':
                index = record['leaf_index']
                assert index == len(seen) and index < 1694
                item = leaves[index]
                path = item['path']
                assert record['signed_path'] == path
                assert record['signed_path_sha256'] == sha(canonical(path))
                assert record['leaf_sha256'] == sha(canonical(item['raw']))
                assert module == f'{PREFIX}.Cell{index:04d}'
                assert member.name == 'lemmas/' + module.replace('.', '/') + '.lean'
                assert record['rows'] == 21 + len(path)
                products, halves, squares = item['raw'][1]
                assert (record['products'], record['halves'], record['squares']) == (
                    len(products), len(halves), len(squares))
                assert f'def system : LinearSystem {record["rows"]} := {path_system(path)}\n' in text
                rows = base_rows + [([sign * ((mask >> i) & 1) for i in range(13)], sign * 20)
                                    for mask, sign in path]
                literal = ('  { row := ' + tab(tab(signed(x) for x in a) for a, _ in rows) +
                           '\n    beta := ' + tab(signed(b) for _, b in rows) + ' }')
                assert literal in text
                assert f'  {{ den := {record["common_denominator"]}\n' in text
                assert 'theorem sound (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) : Good d1Graph w :=\n  leaf_sound system d1Graph data checked w hw hs' in text
                assert re.findall(r'^import (\S+)$', text, re.M) == ['E128Session82f0.FullExplicit.Support']
            else:
                is_root = module == PREFIX + '.Assembly'
                if is_root:
                    index = 0
                    boundaries = {g['root_node']: g['module'] + '.core' for g in plan['groups']}
                    imports = ['E128Session82f0.FullExplicit.Assemble'] + [g['module'] for g in plan['groups']]
                    assert record['leaf_ids'] == list(range(1694))
                else:
                    number = int(module[-3:])
                    group = plan['groups'][number]
                    index, boundaries = group['root_node'], {}
                    assert module == group['module'] and record['leaf_ids'] == group['leaf_ids']
                    imports = ['E128Session82f0.FullExplicit.Assemble'] + [f'{PREFIX}.Cell{i:04d}' for i in group['leaf_ids']]
                assert member.name == 'lemmas/' + module.replace('.', '/') + '.lean'
                assert re.findall(r'^import (\S+)$', text, re.M) == imports
                ids = expected_branches(index, boundaries)
                assert [int(x) for x in re.findall(r'^private theorem branch([0-9]+) :$', text, re.M)] == ids
                for branch in ids:
                    node = nodes[branch]
                    system = path_system(node['path'])
                    block = (f'private theorem branch{branch:04d} :\n'
                        f'    ∀ w : W, (∀ i, 0 ≤ w i) → ({system}).Holds w → Good d1Graph w :=\n'
                        f'  split_sound ({system}) (maskNormal {node["mask"]}) 20 d1Graph\n'
                        f'    {branch_ref(node["left"], boundaries)} {branch_ref(node["right"], boundaries)}\n')
                    assert block in text
                assert text.count('  split_sound ') == len(ids)
                all_branches.extend(ids)
                core_system = 'd1BaseSystem' if is_root else '(' + path_system(nodes[index]['path']) + ')'
                core = ('theorem core :\n'
                    f'    ∀ w : W, (∀ i, 0 ≤ w i) → {core_system}.Holds w → Good d1Graph w :=\n'
                    f'  {branch_ref(index, boundaries)}\n')
                assert core in text
                if is_root:
                    assert ('theorem donor : W9061604VegaDonors.SparseOn true\n'
                            '    (W9061604VegaDonors.ImageRegion (3 : Fin 4)) :=\n'
                            '  d1Sparse_of_core core\n') in text
            seen.append(member.name)
            source_bytes += len(raw)
            maximum_bytes = max(maximum_bytes, len(raw))
            attestations.append([member.name, len(raw), sha(raw), blob(raw)])
    assert seen == [r['path'] for r in files]
    branch_ids = [n['id'] for n in nodes if 'leaf' not in n]
    assert sorted(all_branches) == branch_ids and len(all_branches) == len(set(all_branches)) == 1693
    assert source_bytes == 18967957 == manifest['source_archive']['uncompressed_source_bytes']
    report = {
        'status': 'ALL_EXPLICIT_SOURCE_MEMBERS_AND_CANONICAL_ASSEMBLY_COVERAGE_VERIFIED_NO_LEAN_VERDICT',
        'reviewer_sha256': sha(Path(__file__).read_bytes()),
        'archive_sha256': sha(archive_raw), 'archive_bytes': len(archive_raw),
        'manifest_sha256': sha(read_raw(manifest_path)),
        'packet_sha256': sha(read_raw(packet_path)),
        'member_attestations_sha256': sha(canonical(attestations)),
        'members': len(seen), 'leaf_modules': len(leaves), 'subtree_modules': len(groups),
        'root_modules': 1, 'source_bytes': source_bytes, 'largest_module_bytes': maximum_bytes,
        'branches_exactly_once': len(all_branches), 'max_signed_path_length': max(len(x['path']) for x in leaves),
        'checks': {
            'all_member_path_size_sha256_git_blob_metadata': True,
            'all_leaf_indices_packet_node_hashes_counts_and_signed_path_hashes': True,
            'all_literal_21_base_plus_signed_path_rows_and_beta_tables': True,
            'all_declared_leaf_system_append_chains': True,
            'all_leaf_sound_statement_and_application_shapes': True,
            'all_55_disjoint_subtrees_cover_1694_leaves_in_order': True,
            'all_1693_actual_branch_proof_blocks_match_exact_parent_and_children': True,
            'root_has_only_original_base_hypotheses_and_exact_D1_donor_binding': True,
            'all_import_lists_and_original_credits': True,
            'no_archive_extraction_source_generation_or_Lean_run': True,
        },
        'limitations': [
            'This independently checks source transport, canonical branch scope and assembly coverage. It does not rerun all rational coefficient arithmetic.',
            'Full strict compiler, fresh kernel, literal root type and named-axiom checks remain required.',
            'The D1 donor component is distinct from the full registered 16-vertex result and stock single-file size/runtime acceptance.',
        ],
    }
    output = HERE / 'full-explicit-archive-review-03.json'
    raw = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    output.write_bytes(raw)
    print(json.dumps({'path': str(output.relative_to(ROOT)), 'bytes': len(raw), 'sha256': sha(raw),
                      'members': len(seen), 'branches': len(all_branches), 'source_bytes': source_bytes}))


if __name__ == '__main__':
    main()
