#!/usr/bin/env python3
"""Read-only independent authentication of the completed local E107 component.

Writes only the new review JSON. No compiler or kernel process is executed.
"""
from pathlib import Path
import datetime as dt
import difflib
import hashlib
import json
import re
import subprocess

REPO = Path(__file__).resolve().parents[4]
PACKET = REPO / 'verification/e107-reduced-9538/session-3823'
C = PACKET / 'completion'
OUT = PACKET / 'independent'
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}


def rec(path):
    path = Path(path)
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def checked(path, expected):
    result = rec(path)
    assert result['sha256'] == expected, (str(path), result)
    return result


def parsed_axioms(text):
    rows = []
    for line in text.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        assert match, line
        name, raw = match.groups()
        axioms = [] if raw is None else [x.strip() for x in raw.split(',') if x.strip()]
        assert set(axioms) <= ALLOW
        rows.append({'declaration': name, 'axioms': axioms})
    assert len(rows) == len({x['declaration'] for x in rows})
    return rows


def expected_names(row):
    name = row['module']
    namespace = ('E107Copy91' if re.fullmatch(r'Copy(?:Batch|\d+)', name) else
                 'E107SemanticAssembly3823.ComplementContract' if name.endswith('ComplementContract') else
                 'E107SemanticAssembly3823' if name.startswith('lemmas.E107SemanticAssembly3823.') else None)
    names = []
    for item in row['inline_reports']:
        assert '.' in item or namespace is not None
        names.append(item if '.' in item else namespace + '.' + item)
    return names


def streams(root, command, conditional=False):
    result = {}
    for name in ['stdout', 'stderr']:
        relative = command['label'] + '.' + name if conditional else command[name]
        path = root / relative
        assert path.resolve().is_relative_to(root.resolve())
        result[name] = checked(path, command[name + '_sha256'])
    assert Path(result['stderr']['path']).read_bytes() == b''
    text = Path(result['stdout']['path']).read_text()
    assert re.search(r'(^|\n).*\b(?:error|warning):', text) is None
    return result, text


def main():
    destination = OUT / 'complement-final-review-20261211.json'
    assert not destination.exists(), 'Preserve the completed review'
    cfg_record = checked(C / 'config.json', '23655028a962498c2e051eef39b82cdbcc56e1dbd8d5d89c1976a13d4afff461')
    driver_record = checked(C / 'verify.py', '69533455360c228d4b4a4b070adea5324174028b37402088a0d28a084b643e59')
    result_root = C / 'native-results-003'
    receipt_record = checked(result_root / 'receipt.json', '239fd73812af206aef3a3765c6059146ade6299a014c4d3730ab0376494f0531')
    receipt = json.loads((result_root / 'receipt.json').read_text())
    cfg = json.loads((C / 'config.json').read_text())
    prepared = json.loads((result_root / 'prepared.json').read_text())
    prepared_record = checked(result_root / 'prepared.json', receipt['prepared_sha256'])
    assert prepared['config_sha256'] == receipt['config_sha256'] == cfg_record['sha256']
    assert prepared['driver_sha256'] == receipt['driver_sha256'] == driver_record['sha256']
    assert prepared['repo'] == str(REPO)
    work, base, sdk = [Path(prepared[k]) for k in ('work', 'base', 'sdk')]
    assert work == C / 'native-work-003'
    assert receipt['status'] == 'PASS' and receipt['prior182_component_proved'] is True
    assert receipt['independent_literal_contract_fresh_replay'] == 'PASS'
    assert receipt['complete990_proved'] is False and receipt['official_stock_checker_run'] is False
    assert receipt['canonical_full_parent_object_imported'] is False
    assert cfg['compiler_flags'] == ['-j1', '-s65536', '-M3500', '-DElab.async=false', '-DwarningAsError=true']
    assert cfg['new_source_flags'] == ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
    for name in ['lean', 'leanchecker']:
        observed = checked(sdk / 'bin' / name, cfg[name + '_binary_sha256'])
        assert receipt['toolchain']['binaries'][name]['sha256'] == observed['sha256']
    assert prepared['toolchain'] == receipt['toolchain']
    assert receipt['environment'] == {'LEAN_PATH': ':'.join(map(str, [work, base, sdk / 'lib/lean'])),
                                      'LEAN_SRC_PATH': ':'.join(map(str, [work, base]))}
    sources = []
    expected_staged = []
    for row in cfg['sources']:
        staged = work / (row['module'].replace('.', '/') + '.lean')
        value = checked(staged, row['sha256'])
        assert value['bytes'] == row['bytes'] and value['git_blob'] == row['git_blob']
        data = staged.read_bytes()
        assert re.findall(r'^import\s+(\S+)\s*$', data.decode(), re.M) == row['imports']
        if row['source_kind'] == 'git':
            assert row['source_ref'] == cfg['source_ref'] == '2c5ca191a5326ece13f334c262bce79f8d816863'
            original = subprocess.check_output(['git', '--no-replace-objects', 'cat-file', 'blob',
                                                row['source_ref'] + ':' + row['path']], cwd=REPO)
        else:
            assert row['source_kind'] == 'worktree' and row['group'] == 'assembly'
            original = (REPO / row['path']).read_bytes()
        assert original == data
        expected_staged.append({'module': row['module'], 'sha256': row['sha256'], 'bytes': row['bytes']})
        sources.append({'module': row['module'], 'group': row['group'], 'original_path': row['path'], **value})
    assert len(sources) == 96 and prepared['staged_sources'] == expected_staged
    foundation_path = OUT / 'foundation-final-review-20261211.json'
    foundation = json.loads(foundation_path.read_text())
    foundation_rows = {r['module']: r for r in foundation['modules']}
    base_bindings = []
    expected_objects = {}
    for row in cfg['sources']:
        if row['group'] != 'common':
            continue
        name = row['module']
        prior = foundation_rows[name]
        current_source = checked(base / (name + '.lean'), prior['source']['sha256'])
        current_object = checked(base / (name + '.olean'), prior['object']['sha256'])
        rpath = PACKET / 'residual/modules' / (name + '.json')
        rr = checked(rpath, prior['receipt']['sha256'])
        original_receipt = json.loads(rpath.read_text())
        assert original_receipt['status'] == 'PASS'
        for cmd in original_receipt['commands']:
            assert cmd['exit'] == 0
            for key in ['stdout', 'stderr', 'resources']:
                raw = checked(cmd[key]['path'], cmd[key]['sha256'])
                assert raw['bytes'] == cmd[key]['bytes']
        base_bindings.append({'module': name, 'source_sha256': current_source['sha256'],
                              'object_sha256': current_object['sha256'], 'receipt': str(rpath),
                              'receipt_sha256': rr['sha256']})
        expected_objects[name] = current_object['sha256']
    assert len(base_bindings) == 55
    assert base_bindings == receipt['reused_base_bindings'] == prepared['reused_base_bindings']
    selected = [r for r in cfg['sources'] if r['group'] != 'common']
    assert len(selected) == len(receipt['modules']) == 41 and len(receipt['commands']) == 83
    assert [r['module'] for r in receipt['modules']] == [r['module'] for r in selected]
    modules = []
    census = 0
    for i, (row, result) in enumerate(zip(selected, receipt['modules'])):
        name = row['module']
        rel = Path(name.replace('.', '/') + '.lean')
        assert result['status'] == 'PASS' and result['source_sha256'] == row['sha256']
        obj = checked(work / rel.with_suffix('.olean'), result['object_sha256'])
        assert obj['bytes'] == result['object_bytes']
        expected_objects[name] = obj['sha256']
        compile, kernel = receipt['commands'][2 * i:2 * i + 2]
        flags = cfg['compiler_flags'] + (cfg['new_source_flags'] if row['group'] == 'assembly' else [])
        assert compile['command'] == [str(sdk / 'bin/lean'), '-R', str(work), *flags,
                                      '-o', str(rel.with_suffix('.olean')), str(rel)]
        assert kernel['command'] == [str(sdk / 'bin/leanchecker'), '--verbose', name]
        command_records = []
        for phase, cmd in [('compile', compile), ('kernel', kernel)]:
            assert cmd['label'] == phase + '-' + name and cmd['cwd'] == str(work)
            assert cmd['status'] == 'finished' and cmd['exit_code'] == 0 and cmd['timed_out'] is False
            assert cmd['timeout_seconds'] == 1800 and cmd['max_rss_kib'] > 0
            raw, text = streams(result_root, cmd)
            if phase == 'compile':
                actual = parsed_axioms(text)
                assert [a['declaration'] for a in actual] == expected_names(row)
                assert actual == result['exact_named_axiom_reports']
                census += len(actual)
            else:
                assert text == 'replaying ' + name + '\n'
            command_records.append({'command': cmd, 'streams': raw})
        modules.append({'module': name, 'source': rec(work / rel), 'object': obj,
                        'commands': command_records, 'named_axioms': result['exact_named_axiom_reports']})
    fresh = receipt['commands'][-1]
    assert fresh['label'] == 'contract-fresh-kernel'
    assert fresh['command'] == [str(sdk / 'bin/leanchecker'), '--fresh', '--verbose', cfg['contract']]
    assert fresh['cwd'] == str(work) and fresh['exit_code'] == 0 and fresh['timed_out'] is False
    assert fresh['timeout_seconds'] == 3600 and fresh['status'] == 'finished'
    fresh_streams, fresh_text = streams(result_root, fresh)
    assert fresh_text == 'replaying ' + cfg['contract'] + ' with --fresh\n'
    for first, second in zip(receipt['commands'], receipt['commands'][1:]):
        assert dt.datetime.fromisoformat(first['finished_utc']) <= dt.datetime.fromisoformat(second['started_utc'])
    contract = REPO / 'lemmas/E107SemanticAssembly3823/ComplementContract.lean'
    literal = list(map(int, re.findall(r'\d+', re.search(r'theorem refuted.*?\(\[(.*?)\] : List Nat\)',
                     contract.read_text(), re.S).group(1))))
    assert literal == cfg['indices'] == receipt['indices'] and len(literal) == len(set(literal)) == 182
    conditional_root = C / 'conditional-results-002'
    conditional_record = checked(conditional_root / 'receipt.json', '84d18db04ef54da36510a9fb3d616f3a163343cc02de85f6665f9e716323b03f')
    conditional = json.loads((conditional_root / 'receipt.json').read_text())
    conditional_driver = checked(C / 'verify-conditional.py', '5d62f9147a3d5de5aede0bc7cfe16e933c74b21ed4e18b4faf8c89e916a67b8b')
    assert conditional['driver_sha256'] == conditional_driver['sha256']
    assert conditional['status'] == 'PASS: conditional on remaining808'
    assert conditional['all990_unconditionally_proved'] is False and conditional['official_stock_checker_run'] is False
    assert conditional['component_receipt_sha256'] == receipt_record['sha256']
    assert conditional['config_sha256'] == cfg_record['sha256']
    checked(C / 'source-plan.json', conditional['source_plan_sha256'])
    semantic_path = PACKET / 'semantic/semantic-complete.json'
    semantic_record = checked(semantic_path, '39b6340b6a08b45c1bc7d3efde83b74dbb85912d85773a952bc6d1226ee37396')
    assert conditional['semantic_index_sha256'] == semantic_record['sha256']
    semantic = json.loads(semantic_path.read_text())
    semantic_dependencies = []
    for row in semantic['modules']:
        source = checked(REPO / row['source'], row['source_sha256'])
        obj = checked((REPO / row['source']).with_suffix('.olean'), row['object_sha256'])
        passed = checked(REPO / row['successful_receipt'], row['receipt_sha256'])
        semantic_dependencies.append({'module': row['module'], 'source': source, 'object': obj, 'receipt': passed})
        expected_objects[row['module']] = obj['sha256']
    assert len(semantic_dependencies) == 6
    roots = [REPO, work, base, sdk / 'lib/lean']
    assert conditional['lean_path'] == ':'.join(map(str, roots))
    resolved_dependencies = []
    for name, digest in expected_objects.items():
        candidates = [root / (name.replace('.', '/') + '.olean') for root in roots]
        resolved = next(x for x in candidates if x.exists())
        observed = checked(resolved, digest)
        resolved_dependencies.append({'module': name, 'first_resolvable_object': observed})
    expected_materialized = ['lemmas.E107SemanticAssembly3823.' + n for n in
                             ['ComplementCoverage', 'ComplementCases', 'ComplementContract']]
    assert [x['module'] for x in conditional['materialized_component_objects']] == expected_materialized
    for item in conditional['materialized_component_objects']:
        assert item['sha256'] == expected_objects[item['module']]
        checked(item['path'], item['sha256'])
    final_source = checked(conditional['source'], 'bc203dfe5796808885d1cd8494fb92869d4263bfcb04a3f138745dacbcb8968b')
    final_obj = checked(Path(conditional['source']).with_suffix('.olean'), conditional['object_sha256'])
    name = conditional['module']
    assert name == 'lemmas.E107SemanticAssembly3823.CompleteFromRemaining'
    assert len(conditional['commands']) == 2
    compiler, kernel = conditional['commands']
    assert compiler['command'] == [str(sdk / 'bin/lean'), '-R', str(REPO), *cfg['compiler_flags'],
          *cfg['new_source_flags'], '-o', str(Path(conditional['source']).with_suffix('.olean')), conditional['source']]
    assert kernel['command'] == [str(sdk / 'bin/leanchecker'), '--verbose', name]
    conditional_commands = []
    for cmd in conditional['commands']:
        assert cmd['cwd'] == str(REPO) and cmd['exit_code'] == 0
        raw, text = streams(conditional_root, cmd, True)
        if cmd['label'] == 'compile':
            actual = parsed_axioms(text)
            assert actual == conditional['exact_named_axiom_reports']
            assert [x['declaration'] for x in actual] == ['E107SemanticAssembly3823.' + n for n in
                ['all990Refuted_of_remaining', 'rows_false_of_remaining', 'registered_H2_of_remaining']]
        else:
            assert cmd['label'] == 'kernel' and text == 'replaying ' + name + '\n'
        conditional_commands.append({'command': cmd, 'streams': raw})
    failed_root = C / 'conditional-results-001'
    failed = json.loads((failed_root / 'receipt.json').read_text())
    assert failed['status'] == 'FAILED' and len(failed['commands']) == 1
    assert failed['commands'][0]['exit_code'] == 1
    failure_files = []
    for key in ['stdout', 'stderr']:
        failure_files.append(checked(failed_root / ('compile.' + key), failed['commands'][0][key + '_sha256']))
    assert 'SemanticAssembly.olean' in (failed_root / 'compile.stdout').read_text()
    old_driver = checked(failed_root / 'verify-conditional.py', '8606d065359c858047ec0a970336b0fd6485dcedbcdca9ba091ec7ae80676ce3')
    repair_diff = ''.join(difflib.unified_diff(Path(old_driver['path']).read_text().splitlines(keepends=True),
                                            (C / 'verify-conditional.py').read_text().splitlines(keepends=True)))
    report = {
        'schema': 'e107-independent-final-complement-review-v1', 'session': cfg['session_id'],
        'reviewer': 'audit_prs', 'reviewed_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'status': 'PASS_PRIOR182_AND_CONDITIONAL_COMPOSITION_ACTUAL_RECEIPTS',
        'component_receipt': receipt_record, 'prepared': prepared_record, 'config': cfg_record,
        'component_driver': driver_record, 'source_bindings': sources, 'base_bindings': base_bindings,
        'foundation_review': rec(foundation_path), 'module_reviews': modules,
        'counts': {'staged_sources': 96, 'reused_source_bound_common_modules': 55,
                   'freshly_compiled_and_replayed_prior_component_modules': 41,
                   'component_commands': 83, 'component_named_axiom_reports': census,
                   'prior_indices': 182, 'conditional_commands': 2, 'conditional_named_axiom_reports': 3},
        'literal_contract': rec(contract), 'prior_indices': literal,
        'fresh_contract_replay': {'command': fresh, 'streams': fresh_streams},
        'conditional_composition': {'receipt': conditional_record, 'driver': conditional_driver,
             'source': final_source, 'object': final_obj, 'commands': conditional_commands,
             'named_axioms': conditional['exact_named_axiom_reports'],
             'semantic_index': semantic_record, 'semantic_dependencies': semantic_dependencies,
             'first_resolvable_dependencies': resolved_dependencies,
             'materialized_component_objects': conditional['materialized_component_objects']},
        'path_root_repair': {'failed_receipt': rec(failed_root / 'receipt.json'),
             'failed_driver': old_driver, 'failed_streams': failure_files,
             'exact_driver_diff': repair_diff,
             'review': 'The only repair copies three already checked Complement objects beside their unchanged owned source modules after hash checks, puts the repository package root first, records the copies and rechecks hashes. All102 component/common/semantic module lookups resolve to their exact authenticated objects. No proof source, flags, gate, hypothesis or semantic input changed.'},
        'earlier_rejected_attempts_review': rec(OUT / 'complement-coverage-revision-review-20261211.json'),
        'source_mathematics_review': rec(OUT / 'complement-preexecution-review-20261211.json'),
        'conditional_source_review': rec(OUT / 'conditional-composition-preexecution-review-20261211.json'),
        'scope': 'The182 prior semantic refutations are verified. Registered H2 is proved only conditional on the explicit remaining808 Refuted premise, via the previously checked local Init-only projection.',
        'complete990_unconditional': False, 'official_stock_checker_run': False,
        'reviewer_ran_lean_or_kernel': False,
        'attribution': 'Original proof owners W9061580, W9061629, b95b,92ea,a639 retained; da78 supplied authenticated support146 provenance; session3823 assembled and checked the shared source definitions.',
    }
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(rec(destination), indent=2))


if __name__ == '__main__':
    main()
