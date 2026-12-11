#!/usr/bin/env python3
"""Authenticate existing R2 source transformations and native preflight; no Lean."""
from pathlib import Path
import datetime as dt
import hashlib
import importlib.util
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
REPO = Path(__file__).resolve().parents[4]
P = REPO / 'verification/e107-reduced-9538/session-3823'
R = P / 'canonical-r2'
OUT = P / 'independent'
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}


def rec(path):
    path = Path(path)
    b = path.read_bytes()
    return {'path': str(path), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def check(record):
    path = Path(record['path'])
    if not path.is_absolute():
        path = REPO / path
    observed = rec(path)
    assert observed['sha256'] == record['sha256'], path
    if 'bytes' in record:
        assert observed['bytes'] == record['bytes'], path
    return observed


def axioms(text):
    pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
    assert not pattern.sub('', text).strip(), text
    found = {}
    for name, raw in pattern.findall(text):
        assert name not in found
        values = [x.strip() for x in raw.split(',') if x.strip()]
        assert set(values) <= ALLOW
        found[name] = values
    return found


def main():
    target = OUT / 'r2-preflight-review-20261211.json'
    assert not target.exists()
    index = json.loads((R / 'local-complete.json').read_text())
    assert rec(R / 'local-complete.json')['sha256'] == 'e187e1ceac3be968391ed7e65739b55ebf92ea68f9e54cd8326abdd224c6b9e5'
    file_bindings = {key: check(value) for key, value in index['files'].items()}
    assert index['official_checker_run'] is False and index['registered_problem_solved'] is False
    assert index['numeric_bank_completeness_claimed'] is False
    candidate = Path(file_bindings['canonical_candidate']['path']).read_text()
    assert file_bindings['canonical_candidate']['sha256'] == '0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39'
    manifest = json.loads((R / 'preparation-manifest.json').read_text())
    foundation = json.loads((OUT / 'foundation-final-review-20261211.json').read_text())
    foundation_map = {m['module']: m for m in foundation['modules']}
    semantic = json.loads((P / 'semantic/semantic-complete.json').read_text())
    semantic_map = {m['module'].rsplit('.', 1)[-1]: m for m in semantic['modules']}
    # The complete generator has been read by the reviewer. Importing it only
    # defines constants/functions; main is not called and writes are not used.
    spec = importlib.util.spec_from_file_location('reviewed_r2_generator', R / 'prepare.py')
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    expected_modules = generator.NUMERIC_MODULES + generator.SEMANTIC_MODULES
    assert len(expected_modules) == len(manifest['source_components']) == 60
    assert [m['module'] for m in manifest['source_components']] == expected_modules
    rebuilt = []
    component_reviews = []
    allowed_operations = {'retain exact semantic span only', 'omit custom source import',
                          'move diagnostic outside candidate',
                          'scope numerical option to subsequent declarations',
                          'explicit support visibility/type parameters'}
    for row in manifest['source_components']:
        original = subprocess.check_output(['git', '--no-replace-objects', 'cat-file', 'blob',
                    row['source_commit'] + ':' + row['repository_path']], cwd=REPO)
        assert len(original) == row['bytes'] and hashlib.sha256(original).hexdigest() == row['sha256']
        assert hashlib.sha1(b'blob ' + str(len(original)).encode() + b'\0' + original).hexdigest() == row['git_blob']
        module = row['module']
        if module in foundation_map:
            assert row['source_commit'] == '2c5ca191a5326ece13f334c262bce79f8d816863'
            assert row['sha256'] == foundation_map[module]['source']['sha256']
        else:
            assert row['source_commit'] == '994b07012884966ca2fafb731deb3ad5de0731f9'
            assert row['sha256'] == semantic_map[module]['source_sha256']
        transformed, changes = generator.transform(module, original.decode())
        assert changes == row['transformations']
        assert {c['operation'] for c in changes} <= allowed_operations
        assert len(transformed.encode()) == row['transformed_bytes']
        assert hashlib.sha256(transformed.encode()).hexdigest() == row['transformed_sha256']
        assert all(c['operation'] != 'retain exact semantic span only' or module == 'CopyCore' for c in changes)
        rebuilt.append('/- Source component: ' + module + '. -/\n' + transformed)
        component_reviews.append({'module': module, 'source_commit': row['source_commit'],
             'repository_path': row['repository_path'], 'git_blob': row['git_blob'],
             'source_sha256': row['sha256'], 'source_bytes': row['bytes'],
             'transformed_sha256': row['transformed_sha256'], 'transformed_bytes': row['transformed_bytes'],
             'operations': changes})
    tail = ('namespace ' + generator.NAMESPACE + '\n\n' + generator.PUBLIC_TRACE + generator.RANGE_BODY +
            '\ntheorem main : H1 → H2 → H3 → H4 →\n    ' + generator.PARENT + '.H2 := by\n'
            '  intro h1 h2 h3 h4\n'
            '  exact E107SemanticAssembly3823.registered_H2_of_all_refuted\n'
            '    (all_refuted_of_ranges h1 h2 h3 h4)\n\nend ' + generator.NAMESPACE + '\n')
    body = generator.ATTRIBUTION + '\n'.join(rebuilt) + '\n' + tail
    assert candidate == 'import ' + generator.PARENT_IMPORT + '\n\n' + body
    assert re.findall(r'^import (.+)$', candidate, re.M) == [generator.PARENT_IMPORT]
    assert re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive|class|instance) (\S+)', candidate, re.M) == ['H1', 'H2', 'H3', 'H4']
    assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe)\b', candidate)
    assert all(line.endswith(' in') for line in candidate.splitlines() if line.startswith('set_option '))
    assert generator.RANGE_BODY in candidate and generator.PUBLIC_TRACE in candidate
    assert manifest['range_partition'] == [[0,256],[256,512],[512,768],[768,990]]
    assert [i for lo, hi in manifest['range_partition'] for i in range(lo, hi)] == list(range(990))
    assert 'private def Refuted (i : Nat) : Prop := ∀ (v : Nat → Bool),\n    ¬ Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase (unitsAt i))' in candidate
    diagnostic = Path(file_bindings['diagnostic_source']['path']).read_text()
    audit_names = ['trace_start','trace_extend','trace_finalize','all_refuted_of_ranges','main']
    appended = '\n' + ''.join('#print axioms ' + generator.NAMESPACE + '.' + n + '\n' for n in audit_names)
    assert diagnostic == 'import lemmas.E107SemanticAssembly3823.SemanticRegisteredH2\n\n' + body + appended
    smoke = Path(file_bindings['canonical_child_smoke']['path']).read_text()
    local_smoke = Path(file_bindings['child_smoke_source']['path']).read_text()
    assert local_smoke == smoke.replace('import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2\n',
                                        'import lemmas.E107SemanticAssembly3823.ReductionR2Diagnostic\n', 1)
    sdk = REPO.parent / 'runtime/elan/toolchains/leanprover--lean4---v4.33.1'
    base = REPO.parent / 'runtime/e107-3823/base'
    expected_environment = {'LEAN_PATH': str(REPO)+':'+str(base), 'LEAN_SRC_PATH': str(REPO)+':'+str(base)}
    command_reviews = []
    def verify_command(command, module, phase, memory):
        assert command['exit'] == 0 and command['timed_out'] is False and command['timeout_seconds'] == 1800
        assert command['cwd'] == str(REPO) and command['environment'] == expected_environment
        rel = Path(module.replace('.', '/') + '.lean')
        if phase == 'compile':
            expected = [str(sdk/'bin/lean'), '-DwarningAsError=true', '--memory='+str(memory), '--threads=1',
                        '-R', str(REPO), '-o', str(rel.with_suffix('.olean')), str(rel)]
        else:
            expected = [str(sdk/'bin/leanchecker'), '-v', module]
        assert command.get('argv',command.get('command')) == expected
        check(command.get('binary',command.get('checker_binary')))
        stdout, stderr = check(command['stdout']), check(command['stderr'])
        assert Path(stderr['path']).read_bytes() == b''
        text = Path(stdout['path']).read_text()
        assert re.search(r'(^|\n).*\b(?:error|warning):',text) is None
        assert command['resources']['observer'] == 'os.wait4' and command['resources']['max_rss_kib'] > 0
        if phase == 'kernel':
            assert text == 'replaying '+module+'\n'
        command_reviews.append({'module':module,'phase':phase,'command':command,'stdout':stdout,'stderr':stderr})
        return text
    for key, category, count in [('diagnostic_receipt','flattened',5),('child_smoke_receipt','child_import',2)]:
        receipt=json.loads(Path(file_bindings[key]['path']).read_text())
        assert receipt['status']=='PASS' and receipt['official_checker_run'] is False
        check(receipt['source']);check(receipt['object']);check(receipt['runner'])
        assert [c['phase'] for c in receipt['commands']]==['compile','kernel']
        for command in receipt['commands']:
            raw=verify_command(command,receipt['module'],command['phase'],receipt['memory_limit_mib'])
            assert json.loads(Path(command['stdout']['path']).with_suffix('.json').read_text()) == command
            if command['phase']=='compile':
                found=axioms(raw);assert found==receipt['named_axioms']==index['successful_axiom_reports'][category]
                assert len(found)==count
    ranges=json.loads(Path(file_bindings['ranges_strict_compile']['path']).read_text())
    for field in ['source','object','original_receipt','compile_receipt']:check(ranges[field])
    assert ranges['status']=='PASS_STRICT_COMPILE_RECONCILED_PARSER'
    raw=verify_command(ranges['commands'][0],'lemmas.E107SemanticAssembly3823.ReductionR2Ranges','compile',768)
    assert axioms(raw)==ranges['named_axioms']==index['successful_axiom_reports']['ranges']
    assert len(axioms(raw))==5
    assert json.loads(Path(ranges['compile_receipt']['path']).read_text())==ranges['commands'][0]
    old_observer=json.loads(Path(ranges['original_receipt']['path']).read_text())
    assert old_observer['status']=='FAIL' and old_observer['commands'][0]['exit']==0
    kernel=json.loads(Path(file_bindings['ranges_kernel']['path']).read_text())
    assert kernel['status']=='PASS'
    for field in ['source','object','runner','prior_strict_compile']:check(kernel[field])
    verify_command(kernel,'lemmas.E107SemanticAssembly3823.ReductionR2Ranges','kernel',None)
    static_root=R/'static/attempt-003';lint=json.loads((static_root/'lint-receipt.json').read_text())
    assert lint['source_sha256']==file_bindings['canonical_candidate']['sha256'] and lint['exit_code']==0
    for key in ['stdout','stderr']:assert rec(static_root/('lint.'+key))['sha256']==lint[key+'_sha256']
    assert (static_root/'lint.stderr').read_bytes()==b''
    lint_value=json.loads((static_root/'lint.stdout').read_text());assert lint_value['ok'] is True and not lint_value['errors']
    expected_hypotheses=['∀ i : Nat, i < 256 → E107Copy91.Refuted i',
        '∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i',
        '∀ i : Nat, 512 ≤ i → i < 768 → E107Copy91.Refuted i',
        '∀ i : Nat, 768 ≤ i → i < 990 → E107Copy91.Refuted i']
    assert lint_value['hypotheses']==expected_hypotheses and lint_value['target']==manifest['target']
    upstream=Path(lint['cwd']);upstream_bindings=[]
    for path in ['tools/lint.py','data/catalog.json',lint_value['prerequisite']]:
        original=subprocess.check_output(['git','--no-replace-objects','cat-file','blob',lint['base']+':'+path],cwd=upstream)
        assert (upstream/path).read_bytes()==original
        upstream_bindings.append(rec(upstream/path))
        if path==lint_value['prerequisite']:
            assert rec(upstream/path)['git_blob']==manifest['parent_blob']=='d059dd3b395b1106ce8620566f0614a5247c4f27'
    assert (upstream/manifest['target_path']).read_text()==candidate
    old=R/'inputs/accepted-92ea-reducer.lean'
    old_hypotheses=re.findall(r'^def H[1-4] : Prop := (.+)$',old.read_text(),re.M)
    assert old_hypotheses==['E107Window e107DispatchCase 0 256','E107Window e107DispatchCase 256 256',
                            'E107Window e107DispatchCase 512 256','E107Window e107DispatchCase 768 222']
    incidents=[]
    for incident in index['preserved_incidents']:
        folder=R/incident['path'];assert folder.is_dir()
        files=[rec(p) for p in sorted(folder.iterdir()) if p.is_file()]
        incidents.append({**incident,'files':files})
    report={'schema':'e107-independent-r2-preflight-review-v1','session':'sess-20261211-2010-3823',
        'reviewer':'audit_prs','reviewed_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
        'status':'PASS_SOURCE_PRESERVATION_INTERFACE_AND_NATIVE_PREFLIGHT_PENDING_STOCK',
        'local_index':rec(R/'local-complete.json'),'files':file_bindings,'source_components':component_reviews,
        'component_count':60,'source_transformation_review':'Read the complete generator, recomputed its documented pure transformations from all60 immutable source blobs, matched the transformation manifest and every byte of the complete candidate. Only imports/diagnostics, declaration-scoped numeric options, support-data visibility, explicit type parameters, and the declared unused CopyCore decoder/certified span omission occur.',
        'source_identity_reviews':[rec(OUT/'foundation-final-review-20261211.json'),rec(OUT/'semantic-final-review-20261211.json')],
        'candidate_diagnostic_relation':'Canonical body is byte-identical to the successful flattened diagnostic body. Only the first canonical import is replaced by the reviewed literal-parent diagnostic import, and five named axiom commands are appended.',
        'public_data_definitions':['H1','H2','H3','H4'],'hypotheses':expected_hypotheses,
        'interface_review':['The four semantic Refuted ranges partition all990 indices exactly. No gap, added proposition premise or Boolean-success substitute is present.',
            'Refuted retains its original forall Boolean valuation, not Valid(selectedBase plus ordered case units) meaning.',
            'Public trace_start/trace_extend/trace_finalize accept Nat, Nat-function and List Nat inputs. Extension still requires actual checks=true, and finalization still requires an actual certified empty clause.',
            'The external child import smoke elaborates all three public helpers despite private support data. It checks accessibility/elaboration only and does not discharge a nontrivial certificate or any remaining range hypothesis.',
            'Only the four H definitions remain public support data; all60 original components are included with documented adaptations and original attribution.'],
        'independent_math_assessment':{'reviewer_agent':'/root/lean_environment','scope':'Read-only original ReductionR2Ranges interface','result':'PASS: exact four ranges cover Fin990; explicit semantic Refuted premises and certified/checks/empty-clause trace premises retained; no Lean execution.'},
        'actual_native_commands':command_reviews,'named_axiom_report_counts':{'ranges':5,'flattened':5,'child_import':2},
        'static_lint':{'receipt':rec(static_root/'lint-receipt.json'),'stdout':rec(static_root/'lint.stdout'),'stderr':rec(static_root/'lint.stderr'),'result':lint_value,'unchanged_upstream_files':upstream_bindings},
        'old_boolean_dispatch_comparison':{'archived_source':rec(old),'old_hypotheses':old_hypotheses,'new_hypotheses':expected_hypotheses,'same_candidate_bytes':False},
        'preserved_incidents':incidents,'official_stock_checker_run':False,'registered_problem_solved':False,
        'numeric_bank_completeness_claimed':False,'reviewer_ran_lean_or_kernel':False,
        'remaining_gate':'Exact canonical-import stock checker on the clean single-file candidate. This diagnostic imported the verified literal-parent projection; it is not a stock-checker verdict.'}
    target.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(rec(target),indent=2))


if __name__=='__main__':
    main()
