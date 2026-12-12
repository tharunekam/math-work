#!/usr/bin/env python3
"""Bind the frozen sixteen-shard D1 source plan to independent literal guards.

Only this directory's requests/ and plans/ are written. No Git object, ref,
workflow, active selector, proof source, or independent contract is changed.
The output remains unverified until all strict/kernel/type/axiom gates pass.
"""
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
ROOT = OWNED.parents[2]
SOURCE = '7098ae7a2503e3ad94f5013b83c111c1f370e481'
TREE = '8b502ce5223ee1b289d637bf495dc88589c251d4'
BASE = '8760d5b203650dc2c82b91daa45cc6aacd47cc30'
PREFIX = 'E128Session82f0.FullExplicit.Baseline'
PACKET_SHA = '41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'
MANIFEST_SHA = '71b8e02b1a44cbbcf53be12d2c6edf6943a8e1cf0616633aa7108a8cc1620cbe'
WORKLOAD_SHA = '6174537f12fedfa3eedd9b4a8b479fdd3ab6e079afd7fa268f3b6bebb225118a'
WORKLOAD_DECODED_SHA = '4891d179dbdfb9304ccf157a64ab30f9686d5942c82431211b05b522057c249d'
CONTRACT_REVIEW_SHA = 'ca5af86ad5eb40d9535e4d1d95d6ac8c039dd9a89d754df60a3883ce3089a26d'
CONTRACT_STAGE_SHA = '3d6a4737c0c41d8ae5915ebc4ce90b4e3f5a6e914de6c14781117941f3fa19dc'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def binding(raw):
    return {'bytes': len(raw), 'sha256': sha(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def record(path):
    return {'path': str(path.relative_to(ROOT)), **binding(path.read_bytes())}


def require_binding(raw, expected):
    actual = binding(raw)
    assert all(actual[key] == expected[key] for key in actual), expected


def read_exact(path, digest):
    raw = path.read_bytes()
    assert sha(raw) == digest, str(path)
    return raw


def git(*args, data=None):
    result = subprocess.run(['git', *args], cwd=ROOT, input=data, capture_output=True)
    assert result.returncode == 0, result.stderr.decode(errors='replace')
    return result.stdout


def git_sources(commit, entries):
    """One read-only Git batch; validate every actual blob, not only tree IDs."""
    specifications = []
    for entry in entries:
        path = entry['path']
        assert not path.startswith('/') and ':' not in path and '\n' not in path
        assert all(part not in ('', '.', '..') for part in path.split('/'))
        specifications.append(commit + ':' + path)
    raw = git('cat-file', '--batch', data=('\n'.join(specifications) + '\n').encode())
    offset, result = 0, {}
    for entry in entries:
        end = raw.index(b'\n', offset)
        fields = raw[offset:end].split()
        assert len(fields) == 3 and fields[1] == b'blob', fields
        size = int(fields[2])
        content = raw[end + 1:end + 1 + size]
        assert raw[end + 1 + size:end + 2 + size] == b'\n'
        actual = binding(content)
        assert actual['git_blob'] == fields[0].decode()
        require_binding(content, entry)
        assert entry['path'] not in result
        result[entry['path']] = content
        offset = end + 2 + size
    assert offset == len(raw)
    return result


def write_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + '\n').encode('utf-8')
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, 'Refuse to replace a different existing output: ' + str(path)
    else:
        path.write_bytes(raw)
    return record(path)


def source_entry(item):
    return {key: item[key] for key in ('path', 'module', 'bytes', 'sha256')} | {
        'git_blob': item['git_blob_sha1']}


def contract_value(item):
    path = ROOT / item['path']
    raw = path.read_bytes()
    require_binding(raw, item)
    # Decode bytes directly: universal-newline conversion must not alter a guard.
    text = raw.decode('utf-8')
    assert text.encode('utf-8') == raw
    assert item['module'] == 'E128Expected82f0'
    assert 'E128Expected82f0.exact_type' not in item['theorems']
    return {'module': item['module'], **binding(raw), 'content': text}


def main():
    material_root = OWNED / 'full-source'
    material_files = {
        'request': ('request.json', 'b33d10ddc46ef336498cd75d226d9d86c30aeeecc9105989f22a404c13c298f5'),
        'materializer': ('materialize.py', '27036bf312c0e95052046cf5d39fe990c1935c23c9f48ef93d02a7e2920f471d'),
        'commit_payload': ('commit-payload.txt', 'e4068ef304b72dd388a6f5aebeb3ef53d3fde28eacc2cdeb986abc63514c0aef'),
    }
    materialization = {}
    for key, (filename, digest) in material_files.items():
        path = material_root / filename
        read_exact(path, digest)
        materialization[key] = record(path)
    material_request = json.loads((material_root / 'request.json').read_bytes())
    assert material_request['derived_commit'] == SOURCE and material_request['derived_tree'] == TREE
    assert material_request['base_commit'] == BASE
    assert git('rev-parse', SOURCE + '^{tree}').decode().strip() == TREE
    assert git('rev-parse', SOURCE + '^').decode().strip() == BASE

    template_path = OWNED / 'shards/requests/sibling-left.json'
    template = json.loads(read_exact(template_path,
        '99168a6c049a3251e117a7aa65a8e4c78bbdbc0677e201cfbfcdb074fe3c7a63'))
    common = template['modules'][:-1]
    assert len(common) == 13
    common_names = [m['module'] for m in common]
    assert len(set(common_names)) == 13
    assert all('FastResidual' not in name for name in common_names)
    pins = template['pins']
    require_binding((OWNED / 'harness/pins.json').read_bytes(), pins)

    manifest_path = OWNED / 'review/full-explicit-full-v2-archive-manifest.json.gz'
    manifest_gzip = read_exact(manifest_path,
        '9d699fee59d479d00b223c65ec68056091518b0daf653f8e0d6b2de4b54a0339')
    manifest_raw = gzip.decompress(manifest_gzip)
    assert sha(manifest_raw) == MANIFEST_SHA
    manifest = json.loads(manifest_raw)
    assert manifest['leaf_count'] == 1694 and manifest['assembly_module_count'] == 56
    assert manifest['packet_bindings'] == {'baseline': PACKET_SHA}
    assert manifest['alpha'] == '2/5' and manifest['orientation'] == []
    assert len(manifest['files']) == 1750
    by_module = {r['module']: r for r in manifest['files']}
    assert len(by_module) == 1750
    leaves = []
    for index in range(1694):
        item = by_module[f'{PREFIX}.Cell{index:04d}']
        assert item['kind'] == 'leaf' and item['leaf_index'] == index
        leaves.append(source_entry(item))
    groups = [source_entry(by_module[f'{PREFIX}.Branches.Group{i:03d}']) for i in range(55)]
    assembly = source_entry(by_module[PREFIX + '.Assembly'])

    workload_path = OWNED / 'review/full-explicit-static-workload.json.gz'
    workload_gzip = read_exact(workload_path, WORKLOAD_SHA)
    workload_raw = gzip.decompress(workload_gzip)
    assert sha(workload_raw) == WORKLOAD_DECODED_SHA
    workload = json.loads(workload_raw)
    assignments = workload['proposal_16_balanced_shards']
    assert [a['shard'] for a in assignments] == list(range(16))
    assert all(a['leaf_ids'] == sorted(set(a['leaf_ids'])) for a in assignments)
    assert sorted(i for a in assignments for i in a['leaf_ids']) == list(range(1694))

    contracts_path = HERE / 'contracts/independent-review.json'
    contracts = json.loads(read_exact(contracts_path, CONTRACT_REVIEW_SHA))
    stage_path = HERE / 'contracts/staging-manifest.json'
    contract_stage = json.loads(read_exact(stage_path, CONTRACT_STAGE_SHA))
    for item in contract_stage['files']:
        require_binding((ROOT / item['path']).read_bytes(), item)
    assert contracts['source_commit'] == SOURCE and contracts['source_tree'] == TREE
    assert contracts['published_base_commit'] == BASE and contracts['exact_leaf_count'] == 1694
    assert contracts['decoded_assignment_sha256'] == WORKLOAD_DECODED_SHA
    assert len(contracts['shards']) == 16

    extras = []
    for module in ('E128Session82f0.FullTransfer', PREFIX + '.Result'):
        path = 'lemmas/' + module.replace('.', '/') + '.lean'
        raw = git('show', BASE + ':' + path)
        extras.append({'path': path, 'module': module, **binding(raw)})
    new_modules = [extras[0], *groups, assembly, extras[1]]
    assert len(new_modules) == 58
    # Validate actual derived Git bytes for all 1765 distinct proof sources.
    sources = [*common, *leaves, *new_modules]
    assert len(sources) == len({s['path'] for s in sources}) == 1765
    raw_sources = git_sources(SOURCE, sources)
    base_sources = git_sources(BASE, [*common, *extras])
    assert all(raw_sources[path] == value for path, value in base_sources.items())

    data_paths = [manifest_path, workload_path,
                  OWNED / 'review/rational-squares/independent_square_review.py']
    data = [record(path) for path in data_paths]
    raw_data = git_sources(SOURCE, data)
    base_data = git_sources(BASE, data)
    assert raw_data == base_data
    assert all(raw_data[item['path']] == (ROOT / item['path']).read_bytes() for item in data)

    def check_imports(entries, available):
        available = set(available)
        for entry in entries:
            text = raw_sources[entry['path']].decode('utf-8')
            imports = re.findall(r'^import (\S+)$', text, re.M)
            assert all(name in available or name == 'Mathlib' or name.startswith('Mathlib.')
                       for name in imports), (entry['module'], imports)
            available.add(entry['module'])
        return available

    check_imports(common, set())
    check_imports(new_modules, {*common_names, *(x['module'] for x in leaves)})
    requests = []
    shards = []
    all_cells = []
    literal_contracts = 0
    named_leaf_audits = 0
    for assignment, guard in zip(assignments, contracts['shards']):
        index = assignment['shard']
        sid = f's{index:02d}'
        ids = assignment['leaf_ids']
        assert guard['id'] == sid and guard['leaf_ids'] == ids
        modules = [*common, *(leaves[i] for i in ids)]
        check_imports(modules, set())
        contract = contract_value(guard)
        text = contract['content']
        declared_ids = [int(i) for i in re.findall(r'^theorem cell([0-9]{4})_exact_type\b', text, re.M)]
        assert declared_ids == ids
        expected_theorems = []
        for i in ids:
            module = leaves[i]['module']
            expected_theorems.extend([module + '.checked', module + '.sound',
                                      f'E128Expected82f0.cell{i:04d}_exact_type'])
            # Independent guard tables must equal the exact archived source tables.
            leaf_text = raw_sources[leaves[i]['path']].decode('utf-8')
            rows = re.search(r'\{ row := (.*?)\n    beta := (.*?) \}', leaf_text, re.S)
            assert rows is not None
            row_decl = re.search(rf'^private def cell{i:04d}Rows : Fin (\d+) → Fin 13 → ℤ := (.*)$', text, re.M)
            beta_decl = re.search(rf'^private def cell{i:04d}Betas : Fin (\d+) → ℤ := (.*)$', text, re.M)
            assert row_decl and beta_decl and row_decl[1] == beta_decl[1]
            assert int(row_decl[1]) == by_module[module]['rows']
            assert row_decl[2] == rows[1] and beta_decl[2] == rows[2]
        expected_theorems.extend(['E128Session82f0.FullExplicit.split_sound',
                                  'E128Expected82f0.split_exact_type'])
        assert guard['theorems'] == expected_theorems
        assert len(expected_theorems) == len(set(expected_theorems)) == 3 * len(ids) + 2
        assert f'exact cell{ids[0]:04d}_exact_type w hw hrows' in text
        import_names = re.findall(r'^import (\S+)$', text, re.M)
        assert import_names == [leaves[i]['module'] for i in ids] + ['E128Session82f0.FullExplicit.Assemble']
        cell_ids = ['baseline:' + str(i) for i in ids]
        request = {
            'schema_version': 1, 'kind': 'E128_DONOR_SUPPORT', 'status': 'unverified',
            'source_commit': SOURCE, 'source_tree': TREE, 'source_base_commit': BASE,
            'alpha': '2/5', 'baseline_packet_sha256': PACKET_SHA,
            'pins': pins, 'modules': modules, 'data': data, 'contract': contract,
            'theorems': expected_theorems, 'compile_timeout_seconds': 1800,
            'kernel_timeout_seconds': 1800, 'independent_contract_review': record(contracts_path),
            'support_level': 'full_d1_conditional_leaf_shard', 'shard_id': sid, 'cell_ids': cell_ids,
            'scope': 'Exactly the assigned full2/5 leaves, each retaining its complete signed path; this shard alone is not the whole-domain donor.',
            'whole_domain_binding': False, 'registered_stock_verdict': None,
        }
        request_binding = write_json(HERE / 'requests' / (sid + '.json'), request)
        requests.append(request_binding)
        shards.append({'id': sid, 'cell_ids': cell_ids,
                       'exports': [m['module'] for m in modules], 'request': request_binding})
        all_cells.extend(cell_ids)
        literal_contracts += len(ids)
        named_leaf_audits += 2 * len(ids)

    imported_modules = sorted({name for shard in shards for name in shard['exports']})
    assert len(imported_modules) == 1707
    assert sorted(all_cells, key=lambda s: int(s.split(':')[1])) == ['baseline:' + str(i) for i in range(1694)]
    final_record = contracts['final']
    final_contract = contract_value(final_record)
    expected_final = [PREFIX + '.Assembly.core', PREFIX + '.Assembly.donor',
                      PREFIX + '.Result.alternateHeavyRow',
                      'E128Expected82f0.original_sparse_type', 'E128Expected82f0.four_rows_exact_type']
    assert final_record['theorems'] == expected_final
    assert final_contract['sha256'] == '402cacccfc863f5278b14977a5157e869cfe9277ad40282c981fb122a1875cbc'
    assert all(name in set(imported_modules) | {m['module'] for m in new_modules}
               for name in re.findall(r'^import (\S+)$', final_contract['content'], re.M))
    final_request = {
        'schema_version': 1, 'kind': 'E128_DONOR_SUPPORT', 'status': 'unverified',
        'source_commit': SOURCE, 'source_tree': TREE, 'source_base_commit': BASE,
        'alpha': '2/5', 'baseline_packet_sha256': PACKET_SHA, 'pins': pins,
        'modules': new_modules, 'data': data, 'contract': final_contract,
        'theorems': expected_final, 'compile_timeout_seconds': 1800, 'kernel_timeout_seconds': 1800,
        'independent_contract_review': record(contracts_path),
        'support_level': 'full_d1_assembly_and_four_original_rows',
        'scope': 'Complete full2/5 D1 donor and the four original alternate-heavy rows2,3,5,6. This is not the whole registered16-vertex result.',
        'whole_domain_binding': True, 'registered_stock_verdict': None,
    }
    final_binding = write_json(HERE / 'requests/final.json', final_request)
    requests.append(final_binding)
    plan = {
        'schema_version': 1, 'kind': 'E128_FULL_D1_SHARDS', 'status': 'unverified',
        'source_commit': SOURCE, 'source_tree': TREE, 'source_base_commit': BASE,
        'pins': pins, 'alpha': '2/5', 'baseline_packet_sha256': PACKET_SHA,
        'expected_cell_ids': ['baseline:' + str(i) for i in range(1694)],
        'common_modules': common_names, 'shards': shards,
        'assembly': {'imported_modules': imported_modules, 'request': final_binding,
                     'new_modules': [m['module'] for m in new_modules]},
        'source_materialization': materialization,
        'workload': {'gzip': record(workload_path),
                     'decoded': {'bytes': len(workload_raw), 'sha256': sha(workload_raw)}},
        'source_manifest': {'gzip': record(manifest_path),
                            'decoded': {'bytes': len(manifest_raw), 'sha256': sha(manifest_raw)}},
        'independent_contract_review': record(contracts_path),
        'request_generator': record(Path(__file__).resolve()),
        'scope': 'One complete D1 full2/5 donor certificate and its four original alternate-heavy row consequences; all1694 leaves must pass before root assembly.',
        'whole_domain_binding': True, 'registered_stock_verdict': None,
    }
    plan_binding = write_json(HERE / 'plans/full-d1.json', plan)
    review = {
        'status': 'SOURCE_BOUND_REQUEST_PLAN_GENERATED_NOT_LEAN_VERIFIED',
        'generator': record(Path(__file__).resolve()),
        'plan': plan_binding, 'source_commit': SOURCE, 'source_tree': TREE, 'source_base_commit': BASE,
        'workload': plan['workload'], 'independent_contract_review': record(contracts_path),
        'contract_stage': record(stage_path), 'template': record(template_path),
        'requests': requests, 'shard_count': 16, 'leaf_counts': [len(a['leaf_ids']) for a in assignments],
        'leaf_count': literal_contracts, 'common_source_modules': 13,
        'imported_union_modules': len(imported_modules), 'assembly_new_modules': len(new_modules),
        'distinct_source_modules_bound_directly_to_Git_bytes': len(raw_sources),
        'named_leaf_checked_and_sound_audits': named_leaf_audits,
        'named_independent_leaf_contracts': literal_contracts,
        'final_mandatory_audits': expected_final,
        'checks': {'static_assignments_exact_unmodified_and_disjoint': True,
                   'all_source_bytes_SHA256_Git_blobs_match_derived_commit': True,
                   'foundation_and_extra_final_sources_unchanged_from_frozen_base': True,
                   'all_guard_rows_and_betas_equal_exact_archived_source_tables': True,
                   'all_shard_and_final_import_closures_complete_in_order': True,
                   'all_guard_bytes_preserved_exactly_without_newline_conversion': True,
                   'all_leaf_checked_sound_and_literal_guard_names_covered': True,
                   'contract_objects_excluded_from_export_union': True,
                   'strict_and_kernel_timeouts_unchanged_1800_seconds': True},
        'full_donor_proved': False, 'workflow_activated': False, 'registered_stock_verdict': None,
    }
    review_binding = write_json(HERE / 'plans/build-review.json', review)
    staging = {'status': 'FULL_D1_REQUEST_PLAN_UNVERIFIED_INACTIVE',
               'source_commit': SOURCE, 'source_tree': TREE,
               'files': [record(Path(__file__).resolve()), *requests, plan_binding, review_binding]}
    staging_binding = write_json(HERE / 'plans/staging-manifest.json', staging)
    print(json.dumps({'plan': plan_binding, 'staging': staging_binding,
                      'requests': len(requests), 'leaf_contracts': literal_contracts,
                      'imported_union': len(imported_modules), 'final_new_modules': len(new_modules),
                      'staged_bytes': sum(r['bytes'] for r in staging['files'])}))


if __name__ == '__main__':
    main()
