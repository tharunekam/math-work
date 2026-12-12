"""Plan or emit ordinary branch-proof assembly for the full D1 certificate.

Session sess-20261211-2255-82f0. Leaf sources must have been generated and
individually checked separately. This generator is not a proof oracle; every
emitted branch applies the small independently gated split_sound theorem.
The default mode writes only a complete static coverage/partition plan.
"""
from pathlib import Path
from fractions import Fraction
import argparse
import hashlib
import json
import tarfile

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
ROOT = OWNED.parents[2]
PACKET_SHA = '41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'
PREFIX = 'E128Session82f0.FullExplicit'

# Archive-reader variant of immutable generator8c6a047c. The source rendering,
# branch systems, leaf coverage and proof terms are unchanged. Only the
# independently verified source-byte input and output-plan paths differ.


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, separators=(',', ':'), sort_keys=True).encode()


def system(path):
    text = 'd1BaseSystem'
    for mask, sign in path:
        normal = f'(maskNormal {mask})' if sign == 1 else f'(fun i => -maskNormal {mask} i)'
        beta = '20' if sign == 1 else '(-20)'
        text = f'({text}.append {normal} {beta})'
    return text


def header(imports, namespace):
    return [*(f'import {module}' for module in imports), '',
            '/- Session sess-20261211-2255-82f0. Ordinary full2/5 branch assembly.',
            'Original donor/certificate credit: W9061604/W160/W17/@AmfixXx/@sanchan.',
            'No branch or certificate assumption escapes the exported parent.',
            'Generated source remains unaccepted until strict and fresh-kernel checks. -/', '',
            'set_option autoImplicit false', '', f'namespace {namespace}', '',
            f'open E128Session82f0.Compact {PREFIX}', '']


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-leaves', type=int, default=64)
    parser.add_argument('--emit', action='store_true')
    parser.add_argument('--leaf-archive', required=True)
    parser.add_argument('--leaf-manifest', required=True)
    parser.add_argument('--output-plan', required=True)
    args = parser.parse_args()
    assert 1 <= args.max_leaves <= 128
    packet_raw = (OWNED / 'search/full-2-5/full-2-5-compressed.json').read_bytes()
    assert sha(packet_raw) == PACKET_SHA
    packet = json.loads(packet_raw)
    assert packet['alpha'] == '2/5' and packet['orientation'] == []
    nodes = []
    leaves = []

    def walk(raw, path):
        index = len(nodes)
        node = {'id': index, 'path': path, 'source_node_sha256': sha(canonical(raw))}
        nodes.append(node)
        if raw[0] == 'q':
            leaf_id = len(leaves)
            node.update(kind='leaf', leaf=leaf_id, first=leaf_id, last=leaf_id, count=1)
            leaves.append(node)
        else:
            assert raw[0] == 'b' and len(raw) == 5
            _, normal, bound, ge, le = raw
            assert len(normal) == 13 and all(value in (0, 1) for value in normal)
            assert Fraction(bound) == Fraction(1, 2)
            mask = sum(value << i for i, value in enumerate(normal))
            left = walk(ge, path + [(mask, 1)])
            right = walk(le, path + [(mask, -1)])
            assert nodes[left]['last'] + 1 == nodes[right]['first']
            node.update(kind='branch', mask=mask, left=left, right=right,
                        first=nodes[left]['first'], last=nodes[right]['last'],
                        count=nodes[left]['count'] + nodes[right]['count'])
        return index

    root_id = walk(packet['tree'], [])
    assert root_id == 0 and len(leaves) == 1694 and len(nodes) == 3387
    frontier = []

    def partition(index):
        node = nodes[index]
        if node['count'] <= args.max_leaves:
            frontier.append(index)
        else:
            assert node['kind'] == 'branch'
            partition(node['left'])
            partition(node['right'])

    partition(0)
    groups = []
    for number, index in enumerate(frontier):
        node = nodes[index]
        ids = list(range(node['first'], node['last'] + 1))
        assert len(ids) == node['count']
        groups.append({'group': number, 'root_node': index,
                       'module': f'{PREFIX}.Baseline.Branches.Group{number:03d}',
                       'signed_path': node['path'], 'leaf_ids': ids})
    flattened = [leaf for group in groups for leaf in group['leaf_ids']]
    assert flattened == list(range(1694))
    emitted = []
    emitted_branches = []

    def save(module, lines, covered):
        output = ROOT / ('lemmas/' + module.replace('.', '/') + '.lean')
        output.parent.mkdir(parents=True, exist_ok=True)
        raw = ('\n'.join(lines) + '\n').encode()
        output.write_bytes(raw)
        emitted.append({'module': module, 'path': str(output.relative_to(ROOT)),
                        'sha256': sha(raw), 'bytes': len(raw), 'leaf_ids': covered})

    def proof(index, lines, boundaries):
        if index in boundaries:
            return boundaries[index]
        node = nodes[index]
        if node['kind'] == 'leaf':
            return f'{PREFIX}.Baseline.Cell{node["leaf"]:04d}.sound'
        ge = proof(node['left'], lines, boundaries)
        le = proof(node['right'], lines, boundaries)
        path_system = system(node['path'])
        name = f'branch{index:04d}'
        lines.extend([f'private theorem {name} :',
                      f'    ∀ w : W, (∀ i, 0 ≤ w i) → ({path_system}).Holds w → Good d1Graph w :=',
                      f'  split_sound ({path_system}) (maskNormal {node["mask"]}) 20 d1Graph',
                      f'    {ge} {le}', ''])
        emitted_branches.append(index)
        return name

    if args.emit:
        leaf_manifest_path = Path(args.leaf_manifest).resolve()
        leaf_manifest = json.loads(leaf_manifest_path.read_bytes())
        assert leaf_manifest['packet_sha256'] == PACKET_SHA
        assert leaf_manifest['generated_indices'] == list(range(1694))
        assert len(leaf_manifest['files']) == 1694
        leaf_archive_path = Path(args.leaf_archive).resolve()
        archive_raw = leaf_archive_path.read_bytes()
        archive_binding = leaf_manifest['source_archive']
        assert len(archive_raw) == archive_binding['bytes']
        assert sha(archive_raw) == archive_binding['sha256']
        records = {}
        for record, leaf in zip(leaf_manifest['files'], leaves):
            assert record['leaf_index'] == leaf['leaf']
            assert record['signed_path'] == [list(pair) for pair in leaf['path']]
            assert record['path'] not in records
            records[record['path']] = record
        seen = set()
        with tarfile.open(leaf_archive_path, 'r:gz') as archive:
            for member in archive:
                assert member.isfile() and member.name in records and member.name not in seen
                assert member.uid == member.gid == member.mtime == 0
                assert member.mode == 0o644 and member.uname == member.gname == ''
                assert not member.pax_headers
                record = records[member.name]
                raw = archive.extractfile(member).read()
                assert len(raw) == record['bytes'] and sha(raw) == record['sha256']
                assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == record['git_blob_sha1']
                seen.add(member.name)
        assert seen == set(records)
        for group in groups:
            imports = [f'{PREFIX}.Assemble'] + [
                f'{PREFIX}.Baseline.Cell{leaf:04d}' for leaf in group['leaf_ids']]
            lines = header(imports, group['module'])
            root_proof = proof(group['root_node'], lines, {})
            path_system = system(group['signed_path'])
            lines.extend(['theorem core :',
                          f'    ∀ w : W, (∀ i, 0 ≤ w i) → ({path_system}).Holds w → Good d1Graph w :=',
                          f'  {root_proof}', '', f'end {group["module"]}'])
            save(group['module'], lines, group['leaf_ids'])
        module = f'{PREFIX}.Baseline.Assembly'
        lines = header([f'{PREFIX}.Assemble'] + [group['module'] for group in groups], module)
        boundaries = {group['root_node']: group['module'] + '.core' for group in groups}
        root_proof = proof(0, lines, boundaries)
        lines.extend(['theorem core :',
                      '    ∀ w : W, (∀ i, 0 ≤ w i) → d1BaseSystem.Holds w → Good d1Graph w :=',
                      f'  {root_proof}', '',
                      'theorem donor : W9061604VegaDonors.SparseOn true',
                      '    (W9061604VegaDonors.ImageRegion (3 : Fin 4)) :=',
                      '  d1Sparse_of_core core', '', f'end {module}'])
        save(module, lines, list(range(1694)))
        assert sorted(emitted_branches) == sorted(node['id'] for node in nodes if node['kind'] == 'branch')
        assert len(emitted_branches) == 1693

    result = {'session_id': 'sess-20261211-2255-82f0',
              'kind': 'FULL_D1_ORDINARY_BRANCH_ASSEMBLY_PLAN',
              'generator_sha256': sha(Path(__file__).read_bytes()),
              'packet_sha256': PACKET_SHA, 'alpha': '2/5', 'orientation': [],
              'leaf_count': len(leaves), 'branch_count': len(nodes) - len(leaves),
              'max_depth': max(len(leaf['path']) for leaf in leaves),
              'max_leaves_per_group': args.max_leaves, 'groups': groups,
              'group_count': len(groups), 'every_leaf_exactly_once': True,
              'assembly_strategy': 'Every internal node applies the ordinary split_sound theorem to its two exact signed children.',
              'emitted': emitted, 'emitted_source_bytes': sum(record['bytes'] for record in emitted),
              'lean_acceptance': False, 'full_donor_proved': False,
              'registered_stock_verdict': False}
    output = Path(args.output_plan).resolve()
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'uncompiled_assembly_sources' if args.emit else 'plan_only',
                      'groups': len(groups), 'sizes': [len(group['leaf_ids']) for group in groups],
                      'emitted_bytes': result['emitted_source_bytes'],
                      'plan_sha256': sha(output.read_bytes())}), flush=True)


if __name__ == '__main__':
    main()
