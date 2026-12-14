#!/usr/bin/env python3
"""Static peer review of the frozen E1191 artifact reader; no archive execution."""
import ast
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

ROOT = Path('/workspace/scratch/448e01ac7b0a')
HERE = ROOT / 'e1191-026b/fixed-width'
OUT = HERE / 'review/artifact-reader-peer-review.json'
checks = []

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def ck(condition, label, actual=None):
    checks.append({'check': label, 'ok': bool(condition), 'actual': actual})
    if not condition:
        raise ValueError(label)

def funcs(text):
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.FunctionDef):
            result[node.name] = ast.get_source_segment(text, node)
        elif isinstance(node, ast.ClassDef):
            for method in node.body:
                if isinstance(method, ast.FunctionDef):
                    result[node.name + '.' + method.name] = ast.get_source_segment(text, method)
    return result

def consts(text):
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return result

def binding(path):
    b = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(b), 'sha256': sha(b), 'git_blob': blob(b)}

def main():
    if OUT.exists():
        raise FileExistsError('Preserve the frozen reader review')
    old_path = ROOT / 'e1191-026b/authenticate.py'
    new_path = HERE / 'auth/authenticate.py'
    old, new = old_path.read_text(), new_path.read_text()
    ck(sha(old.encode()) == 'f0fc16390d0cc5d9aed2ab588aac7810b21fa4bfcf2db5a87e04ba84baba409a', 'Exact historically executed original reader')
    ck(sha(new.encode()) == 'c17bb0263f474d770ed38a54fe63b5c8a9a585735253877b88061864d7a2a07b' and len(new.encode()) == 36393, 'Exact adapted reader bytes')
    edits = json.loads((HERE / 'auth/exact-edits.json').read_text())
    rebuilt = old
    for i, edit in enumerate(edits):
        ck(rebuilt.count(edit['old']) == edit['occurrences'], 'Exact edit occurrence count:' + str(i))
        rebuilt = rebuilt.replace(edit['old'], edit['new'])
    ck(rebuilt == new, 'Entire reader differs only by enumerated reviewed edits')
    oldf, newf = funcs(old), funcs(new)
    stable = ['need', 'sha', 'git_blob', 'unique_json', 'safe_path', 'lean_inventory', 'axiom_reports', 'native_header', 'Audit.done', 'Audit.git', 'Audit.container', 'Audit.resources', 'Audit.run']
    for name in stable:
        ck(newf[name] == oldf[name], 'Critical authentication function unchanged:' + name)
    ck(set(newf) == set(oldf), 'No additional reader functions or hidden execution path')
    compile(new, str(new_path), 'exec')
    ck(True, 'Reader Python syntax checked without invocation')
    c = consts(new)
    manifest_path = HERE / 'packet/source-bindings.json'
    manifest_bytes = manifest_path.read_bytes(); m = json.loads(manifest_bytes)
    ck(c['MANIFEST_SHA'] == sha(manifest_bytes) == '02cee00212fc58ca60b3b6b0c40d2cdf253e37b2ccbf5e8d2a8dbbea0d181e75', 'Reader default pins the exact independently reviewed gate manifest')
    ck(c['CLAIM'] == m['new_claim_commit'] == '521460f935db30a6334e84364af75f96de42f757', 'Exact fixed-width atomic claim')
    ck(c['REL'] == 'verification/erdos1191/session-026b/fixed-width-lower-mass/' and c['WORKFLOW'] == '.github/workflows/e1191-fixed-width-026b.yml', 'Exact owned controls and workflow paths')
    ck(c['MODULES'] == [r['module'] for r in m['sources']] and len(c['MODULES']) == 12, 'Exact12-module order')
    counts = {'expected_dependency_modules': 10, 'expected_target_modules': 12, 'expected_generated_public_reports': 104, 'expected_original_compile_reports': 18, 'expected_setup_and_proof_command_count': 40, 'expected_independent_expanded_contracts': 2, 'expected_native_object_and_companion_count': 26}
    ck(c['COUNTS'] == counts and {k:m[k] for k in counts} == counts, 'All12/104/18/40/2/26 dimension constants')
    contract = HERE / 'review/ExpectedTypesFixedWidth026b.lean'
    ck(c['CONTRACTS'] == {'ExpectedTypesFixedWidth026b': sha(contract.read_bytes())} and sha(contract.read_bytes()) == 'ac562a439d3a3f5c49087a9655caab183be2646de0606188870b118b62a0c725', 'Both independent literal contracts bound by exact source hash')
    for key, mk in [('BASE','baseline_commit'), ('LEAN','lean_commit'), ('FC','formal_conjectures_commit'), ('MATHLIB','mathlib_commit'), ('EXECUTABLES','executable_sha256')]:
        ck(c[key] == m[mk], 'Reviewed immutable runtime/source pin:' + key)
    ck(c['ALLOWED'] == {'propext','Classical.choice','Quot.sound'}, 'Only three standard axioms allowed')
    expected_controls = ['source-bindings.json','accepted-source-bindings.json','dependency-provenance.json','source_inventory.py','check.py','prepared-workflow.yml']
    ck(c['CONTROLS'] == expected_controls, 'Only unrelated extension control removed')
    accepted = json.loads((HERE / 'packet/accepted-source-bindings.json').read_text())
    ck(m['sources'][:10] == accepted['sources'][:10], 'All first10 original accepted rows retained unchanged')
    ck({n:m['audit_names'][n] for n in c['MODULES'][:10]} == {n:accepted['audit_names'][n] for n in c['MODULES'][:10]}, 'All first10 original public audit names retained')
    ck(sum(len(x) for x in m['audit_names'].values()) == 104 and sum(len(r['inventory']['original_prints']) for r in m['sources']) == 18, 'Independent total122 named reports')
    names = ['runtime-download','runtime-extract','runtime-version','mathlib-cache'] + [name.replace('.','_') + suffix for name in c['MODULES'] for suffix in ['-compile','-axioms','-kernel']]
    ck(len(names) == 40 and len(set(names)) == 40, 'Exact unique40-command plan')
    expected = set(c['CONTROLS']) | {'source-authentication.json','artifact-manifest.json'}
    objects = set()
    for row in m['sources']:
        expected.add('sources/' + row['stage_path'])
        expected.add('audits/Audit_' + row['module'].replace('.','_') + '.lean')
        obj = 'objects/' + row['stage_path'][:-5] + '.olean'
        objects.add(obj)
        if row['native_module_companions_expected']:
            objects.update([obj + '.private', obj + '.server'])
    expected |= {'extraction/W96WeightInput.lean','extraction/W96-source.lean','extraction/prepare_weight_input.py','source-extraction.json'}
    expected |= {'extraction/regenerate.' + x for x in ['stdout','stderr','resources']}
    expected |= {'commands.json','module-results.json','runtime-archive.json','runtime-executables.json','runtime-pins.json','lake-manifest.json','lean-toolchain'}
    expected |= objects | {name + '.' + x for name in names for x in ['stdout','stderr','resources']}
    ck(len(objects) == 26 and len(expected) == 192, 'Independent exact26-object/192-member expected archive')
    prepared = json.loads((HERE / 'auth/preparation-review.json').read_text())
    ck(sorted(expected) == prepared['complete_expected_member_inventory'] and names == prepared['command_plan'], 'Author inventory agrees with independent reconstruction')
    ck('need(set(self.names) == expected and len(self.names) == 192' in newf['Audit.gates'], 'Success requires exact whole member-set equality, not count alone')
    ck('z.testzip() is None' in newf['Audit.container'] and 'len(set(self.names)) == len(self.names)' in newf['Audit.container'], 'Every original member CRC and unique path retained')
    ck('stat.S_IFMT(info.external_attr >> 16) in {0, stat.S_IFREG}' in newf['Audit.container'], 'Nonregular or encrypted archive members rejected')
    ck('"sha256:" + sha(raw) == a["digest"]' in newf['Audit.metadata'], 'Complete original ZIP size/digest bound to actual API metadata')
    ck('run["head_sha"] == self.a.commit' in newf['Audit.metadata'] and 'run["path"] == WORKFLOW' in newf['Audit.metadata'] and 'run["id"] == self.a.run_id' in newf['Audit.metadata'], 'Actual run/head/workflow identity cannot be inferred from result status alone')
    ck('need(self.controls["prepared-workflow.yml"] == self.git(self.a.commit, WORKFLOW)' in newf['Audit.source'], 'Actual active workflow bytes bind to committed reviewed controls')
    ck('raw == original and git_blob(original) == row["original_blob"]' in newf['Audit.source'], 'Original dependency full bytes and Git objects independently compared')
    ck('need(sha(raw) == CONTRACTS[name]' in newf['Audit.source'], 'Literal original proposition contract bytes mandatory')
    ck('need(logged == cmds' in newf['Audit.commands'], 'Every command receipt must agree with raw actual job log')
    ck('need(c["argv"] == argv and c["cwd"] == cwd and c["timeout_seconds"] == seconds' in newf['Audit.commands'], 'Exact command argv/cwd/timeout gates preserved')
    ck('need(c["executed_argv"] == expected' in newf['Audit.commands'] and 'sha(z.read(c["name"] + "." + suffix)) == c[suffix + "_sha256"]' in newf['Audit.commands'], 'Actual execution wrapper and all raw streams bound')
    ck('need(all(c["exit_code"] == 0 for c in cmds[:-1])' in newf['Audit.commands'], 'No command may follow a failed command')
    ck('native_header(raw)' in newf['Audit.gates'] and '"replaying " + name' in newf['Audit.gates'], 'Full native header checks plus actual target kernel marker required')
    ck('len(reports) == 122 and len(native_rows) == 26' in newf['Audit.gates'] and 'len(rows) == 12 and len(self.cmds) == 40' in newf['Audit.gates'], 'Complete success cannot use partial proof/module/report/object prefixes')
    ck('"failure.json" not in self.names' in newf['Audit.gates'], 'Complete success rejects any failure receipt')
    ck('AUTHENTICATED_FAILED_RESEARCH_PREFIX' in newf['Audit.gates'], 'Real failed gate remains a separate nonacceptance status')
    main_node = next(n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef) and n.name == 'main')
    ret = main_node.body[-1];ck(isinstance(ret,ast.Return), 'Actual final exit predicate extracted from main')
    predicate = compile(ast.Expression(body=ret.value), '<actual-final-exit-predicate>', 'eval')
    cases = []
    for status in ['AUTHENTICATED_COMPLETE_RESEARCH_GATE','AUTHENTICATED_FAILED_RESEARCH_PREFIX','SOURCE_PREFLIGHT_ONLY_NO_NATIVE_ACCEPTANCE','REJECTED_OR_INCOMPLETE_EVIDENCE']:
        for require in [False,True]:
            result = eval(predicate, {'__builtins__': {}}, {'audit':SimpleNamespace(report={'status':status}), 'args':SimpleNamespace(require_pass=require)})
            want = 1 if status == 'REJECTED_OR_INCOMPLETE_EVIDENCE' or require and status != 'AUTHENTICATED_COMPLETE_RESEARCH_GATE' else 0
            ck(result == want, 'Actual strict exit predicate:' + status + '/' + str(require))
            cases.append({'status':status,'require_pass':require,'exit_code':result})
    ck(newf['main'].index('with args.output.open("x")') < newf['main'].index('return 1 if'), 'Strict failed-prefix exit occurs only after exclusive receipt preservation')
    ck('need(not args.output.exists()' in newf['main'], 'Prior receipts cannot be overwritten')
    checked_files = [new_path, old_path, HERE/'auth/exact-edits.json', HERE/'auth/minimal-reader.patch', HERE/'auth/preparation-review.json', manifest_path, contract, HERE/'review/gate-peer-review.json']
    report = {'schema':'e1191-fixed-width-artifact-reader-independent-review-v1','status':'PASS_STATIC_REVIEW_ACTUAL_AUTHENTICATION_PENDING','session_id':'sess-20261214-0607-026b','claim_commit':c['CLAIM'],'checks':checks,'check_count':len(checks),'failed_checks':sum(not x['ok'] for x in checks),'files':[binding(p) for p in checked_files],'unchanged_critical_functions':stable,'dimensions':{'modules':12,'named_reports':122,'commands':40,'native_objects':26,'literal_contracts':2,'archive_members':192},'independently_reconstructed_archive_inventory':sorted(expected),'isolated_exit_predicate_cases':cases,'semantic_findings':['The only semantic strengthening is --require-pass, which refuses failed prefixes and source-only preflight after saving their truthful reports.','Runtime/archive/executable hash records are authenticated; the full installed runtime binary payloads themselves are not archived.','Per-target native replay is required. No fresh full Mathlib import-closure replay is asserted.','Very early incomplete failures may be conservatively rejected instead of authenticated as a prefix; this does not permit false complete acceptance.','Future actual use must retain the frozen default manifest digest and bind genuine GitHub metadata/source head. No actual run, job, artifact or success is assumed by this source review.'],'blockers':[],'execution_boundary':{'reader_main_executed':False,'source_or_archive_authenticated':False,'artifact_downloaded':False,'lean_executed':False,'network_accessed':False,'remote_refs_mutated':False,'reviewed_files_modified':False,'only_final_boolean_exit_expression_evaluated':True}}
    b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();OUT.write_bytes(b)
    print(json.dumps({'status':report['status'],'checks':len(checks),'failed_checks':report['failed_checks'],'report':str(OUT),'bytes':len(b),'sha256':sha(b),'git_blob':blob(b)}))

if __name__ == '__main__':
    main()
