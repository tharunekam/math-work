#!/usr/bin/env python3
"""Independent static review of the frozen finite E1191 native gate.

This script does not execute the builder, gate, Lean, network, or Git mutations.
It parses reviewed source and checks the actual frozen bytes and interfaces.
"""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/448e01ac7b0a')
HERE = ROOT / 'e1191-026b/fixed-width'
OLD = ROOT / 'e1191-026b/verifier/packet'
PACKET = HERE / 'packet'
OUT = HERE / 'review/gate-peer-review.json'
checks = []

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def bound(path):
    b = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(b), 'sha256': sha(b), 'git_blob': blob(b)}

def ck(condition, label, actual=None):
    checks.append({'check': label, 'ok': bool(condition), 'actual': actual})
    if not condition:
        raise ValueError(label)

def functions(s):
    return {n.name: ast.get_source_segment(s, n) for n in ast.parse(s).body if isinstance(n, ast.FunctionDef)}

def constants(s):
    answer = {}
    for n in ast.parse(s).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name):
            try:
                answer[n.targets[0].id] = ast.literal_eval(n.value)
            except (ValueError, TypeError):
                pass
    return answer

def main():
    if OUT.exists():
        raise FileExistsError('Preserve the frozen independent review')
    old = (OLD / 'check.py').read_text()
    new = (PACKET / 'check.py').read_text()
    oldf, newf = functions(old), functions(new)
    oldc, newc = constants(old), constants(new)
    manifest = json.loads((PACKET / 'source-bindings.json').read_text())
    accepted = json.loads((PACKET / 'accepted-source-bindings.json').read_text())
    provenance = json.loads((PACKET / 'dependency-provenance.json').read_text())
    summary = json.loads((PACKET / 'preparation-summary.json').read_text())
    oldm = json.loads((OLD / 'source-bindings.json').read_text())
    ck(sha(old.encode()) == '85cd1019eb36127ba6b3fb25a35c3fc7122686cf526fce53ee5bbd0a4b917251', 'Exact accepted predecessor driver')
    ck(sha(new.encode()) == 'dc4e914e4cd97408130a022b879b7212604ea180aee947410635a80afa5a10a4', 'Exact reviewed new driver')
    stable = ['need', 'sha', 'write', 'git', 'executable_pins', 'command', 'diagnostics', 'copy', 'module_path', 'immutable', 'extraction', 'axiom_reports', 'artifact_manifest']
    ck(set(newf) == set(stable + ['source', 'setup', 'check']), 'Exact driver function inventory')
    for name in stable:
        ck(newf[name] == oldf[name], 'Accepted helper preserved verbatim: ' + name)
    ck(newf['setup'].replace('e1191-fixed-width-026b-runtime', 'e1191-late-annular-026b-runtime') == oldf['setup'], 'Setup has only reviewed runtime-directory change')
    ck(newf['check'].replace('each of 12 actual target modules; not a replay of the full Mathlib import closure', 'each of 31 actual target modules; not a replay of the full Mathlib import closure') == oldf['check'], 'Compile/audit/kernel loop has only reported count change')
    ck(new[new.index('if __name__ == "__main__":'):] == old[old.index('if __name__ == "__main__":'):], 'Failure/rethrow/final artifact sealing entry point is exact')
    for name in ['source_inventory.py', 'accepted-source-bindings.json', 'dependency-provenance.json']:
        ck((PACKET / name).read_bytes() == (OLD / name).read_bytes(), 'Original control bytes unchanged: ' + name)
    ck(sha((PACKET / 'accepted-source-bindings.json').read_bytes()) == '522cf2af4848a40a2eb083050c28c7cf4ce8a3da1e95f200dd758634738506c4', 'Historical15-module accepted reference exact hash')
    for name in ['BASE', 'FC', 'MATHLIB', 'LEAN', 'GENERATED_SHA', 'ALLOWED', 'EXECUTABLE_SHA256', 'PACKAGE_REVISIONS', 'LEAN_ARCHIVE_SHA256', 'LEAN_ARCHIVE_BYTES', 'FC_MANIFEST_SHA256']:
        ck(newc[name] == (oldm['package_revisions'] if name == 'PACKAGE_REVISIONS' else oldc[name]), 'Accepted runtime/source constant unchanged: ' + name)
    ck(newc['CLAIM'] == manifest['new_claim_commit'] == '521460f935db30a6334e84364af75f96de42f757', 'Exact own atomic claim binding')
    for key in ['formal_conjectures_commit', 'mathlib_commit', 'lean_version', 'lean_commit', 'lean_archive_sha256', 'lean_archive_bytes', 'formal_manifest_sha256', 'package_revisions', 'executable_sha256']:
        ck(manifest[key] == oldm[key], 'Manifest trusted runtime pin unchanged: ' + key)
    ck(newc['ALLOWED'] == {'propext', 'Classical.choice', 'Quot.sound'}, 'Only three standard axioms allowed')
    for key, name in [('dependency_provenance_sha256', 'dependency-provenance.json'), ('source_inventory_sha256', 'source_inventory.py'), ('driver_sha256', 'check.py'), ('workflow_sha256', 'prepared-workflow.yml')]:
        ck(manifest[key] == sha((PACKET / name).read_bytes()), 'Actual packet hash binding: ' + key)
    for row in summary['packet_files']:
        actual = bound(PACKET / row['path'])
        ck(all(actual[k] == row[k] for k in ['bytes', 'sha256', 'git_blob']), 'Preparation inventory actual file bytes: ' + row['path'])
    for path in [PACKET / 'check.py', PACKET / 'source_inventory.py', HERE / 'build_packet.py']:
        compile(path.read_text(), str(path), 'exec')
        ck(True, 'Python syntax checked without execution: ' + path.name)
    ck(manifest['sources'][:10] == provenance['sources'] == accepted['sources'][:10], 'Exact first10 accepted source rows, not reconstructed approximations')
    ck(len(provenance['sources']) == 10 and len(provenance['extraction_inputs']) == 2, 'Original dependency and W96 extraction input counts')
    ck(manifest['registered_H2_proved'] is False and manifest['root_proved'] is False and manifest['stock_verdict'] is None, 'Research-only scope is explicit')
    ck(manifest['accepted_baseline'] == newc['ACCEPTED_BASELINE'], 'Historical receipt metadata binding matches driver')
    for key in oldc['ACCEPTED_BASELINE']:
        if key not in ['scope', 'source_transformation']:
            ck(newc['ACCEPTED_BASELINE'][key] == oldc['ACCEPTED_BASELINE'][key], 'Historical accepted receipt preserved: ' + key)
    spec = importlib.util.spec_from_file_location('independent_frozen_source_inventory', PACKET / 'source_inventory.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    inv = module.inventory
    new_source_files = {
        'lemmas.E1191Session026b.FixedWidthLowerMass': HERE / 'source/FixedWidthLowerMass.lean',
        'ExpectedTypesFixedWidth026b': HERE / 'review/ExpectedTypesFixedWidth026b.lean',
    }
    ck(sha(new_source_files['lemmas.E1191Session026b.FixedWidthLowerMass'].read_bytes()) == '6cd37df81488b7af270883e1882bdbbc316ea421c44d7ec0d298b4f8dbd99bd8', 'Original author-frozen candidate proof exact bytes')
    ck(sha(new_source_files['ExpectedTypesFixedWidth026b'].read_bytes()) == 'ac562a439d3a3f5c49087a9655caab183be2646de0606188870b118b62a0c725', 'Independent pre-candidate literal contracts exact bytes')
    ck((PACKET / 'ExpectedTypesFixedWidth026b.lean').read_bytes() == new_source_files['ExpectedTypesFixedWidth026b'].read_bytes(), 'Packet contracts are identical to independent source')
    seen = set()
    public_count, original_count, object_count = 0, 0, 0
    graph = []
    for row in manifest['sources']:
        name = row['module']
        ck(name not in seen, 'Unique module: ' + name)
        ck(row['stage_path'] == name.replace('.', '/') + '.lean', 'Exact module filesystem path: ' + name)
        actual_inv = row['inventory']
        if name in new_source_files:
            b = new_source_files[name].read_bytes()
            ck(len(b) == row['candidate_bytes'] and sha(b) == row['candidate_sha256'] and blob(b) == row['candidate_git_blob'], 'New source complete byte/Git identity: ' + name)
            actual_inv = inv(b.decode())
            ck(actual_inv == row['inventory'], 'Independently recomputed source inventory: ' + name)
            ck(row['native_module_companions_expected'] == b.startswith(b'module\n'), 'Actual new object-mode header binding: ' + name)
            ck(row['candidate_path'] == newc['NEW_PATHS'][name] and actual_inv['imports'] == newc['NEW_IMPORTS'][name], 'Exact owned path and import list: ' + name)
        imports = [line.split()[-1] for line in actual_inv['imports'] if line.split()[-1].split('.')[0] not in {'Mathlib', 'Init', 'Std', 'Lean', 'Lake'}]
        ck(imports == row['internal_imports'] and set(imports) <= seen, 'Closed ordered internal import graph: ' + name)
        names = [x['name'] for x in actual_inv['public_declarations']]
        ck(names == manifest['audit_names'][name], 'Complete public axiom audit names: ' + name)
        if name in newc['NEW_NAMES']:
            ck(names == newc['NEW_NAMES'][name] and actual_inv['original_prints'] == [], 'Exact new public names and absence of added commands: ' + name)
        else:
            ck(names == accepted['audit_names'][name], 'Accepted dependency public inventory unchanged: ' + name)
        public_count += len(names)
        original_count += len(actual_inv['original_prints'])
        object_count += 3 if row['native_module_companions_expected'] else 1
        graph.append({'module': name, 'imports': imports, 'public_reports': len(names), 'original_reports': len(actual_inv['original_prints']), 'native_object_count': 3 if row['native_module_companions_expected'] else 1})
        seen.add(name)
    modules = [x['module'] for x in manifest['sources']]
    expected = {'expected_dependency_modules': 10, 'expected_target_modules': 12, 'expected_generated_public_reports': 104, 'expected_original_compile_reports': 18, 'expected_setup_and_proof_command_count': 40, 'expected_independent_expanded_contracts': 2, 'expected_native_object_and_companion_count': 26}
    ck(modules == newc['MODULES'] and len(modules) == 12, 'Exact12-module ordered gate')
    ck(public_count == 104 and original_count == 18 and object_count == 26 and 4 + 3 * len(modules) == 40, 'Independently derived104+18reports/26objects/40commands')
    ck(newc['EXPECTED_COUNTS'] == expected and {k:manifest[k] for k in expected} == expected, 'Every required dimension fixed exactly')
    workflow_text = (PACKET / 'prepared-workflow.yml').read_text()
    workflow = yaml.load(workflow_text, Loader=yaml.BaseLoader)
    prefix = 'verification/erdos1191/session-026b/fixed-width-lower-mass'
    wfpath = '.github/workflows/e1191-fixed-width-026b.yml'
    ck(workflow['on'] == {'push': {'branches': ['swarm/problem-Erdos1191.erdos_1191.parts.i'], 'paths': [wfpath]}}, 'Only owned workflow installation on exact branch triggers native job')
    ck(workflow['permissions'] == {'contents': 'read'}, 'Read-only GitHub token; no source/ref publication')
    ck(workflow['concurrency'] == {'group': 'e1191-fixed-width-026b', 'cancel-in-progress': 'false'}, 'Scoped concurrency preserves ongoing runs')
    ck(set(workflow['jobs']) == {'fixed-width'}, 'Single exact job')
    job = workflow['jobs']['fixed-width']
    ck(job['if'] == "github.repository == 'tharunekam/math-work'" and job['runs-on'] == 'ubuntu-24.04' and job['timeout-minutes'] == '120', 'Exact repository/runner/timeout')
    steps = job['steps'];ck(len(steps) == 8, 'Exact8-step workflow')
    checkouts = [s for s in steps if s.get('uses', '').startswith('actions/checkout@')]
    ck(len(checkouts) == 3 and all(s['uses'] == 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262' for s in checkouts), 'All three checkout actions use accepted full SHA')
    ck(all(s['with']['persist-credentials'] == 'false' for s in checkouts), 'No persisted checkout credentials')
    ck(checkouts[0]['with']['ref'] == '${{ github.sha }}' and checkouts[0]['with']['path'] == 'harness', 'Actual workflow head checkout')
    ck(checkouts[1]['with']['ref'] == newc['BASE'] and checkouts[1]['with']['path'] == 'baseline', 'Immutable original source checkout')
    ck(checkouts[2]['with'] == {'repository': 'google-deepmind/formal-conjectures', 'ref': newc['FC'], 'path': 'formal', 'persist-credentials': 'false'}, 'Exact original Formal Conjectures checkout')
    hp = set(checkouts[0]['with']['sparse-checkout'].splitlines())
    bp = set(checkouts[1]['with']['sparse-checkout'].splitlines())
    expected_hp = {'/' + wfpath, '/' + prefix + '/'} | {'/' + x['candidate_path'] for x in manifest['sources']} | {'/' + x['candidate_path'] for x in provenance['extraction_inputs']}
    expected_bp = {'/' + x['original_path'] for x in provenance['sources']} | {'/' + x['original_path'] for x in provenance['extraction_inputs']}
    ck(hp == expected_hp and bp == expected_bp, 'Exact sparse paths contain every candidate/contract/dependency/extraction input')
    runsteps = [s for s in steps if 'run' in s]
    expected_runs = ['python3 -I -u harness/' + prefix + '/check.py ' + mode for mode in ['source', 'setup', 'check', 'manifest']]
    ck([s['run'] for s in runsteps] == expected_runs, 'Only exact source/setup/check/manifest driver invocations, in order')
    shell_syntax = []
    for s in runsteps:
        p = subprocess.run(['bash', '-n'], input=s['run'].encode(), capture_output=True)
        ck(p.returncode == 0 and p.stdout == p.stderr == b'', 'Shell syntax-only check: ' + s['name'])
        shell_syntax.append({'step': s['name'], 'argv': ['bash', '-n'], 'input_sha256': sha(s['run'].encode()), 'exit_code': p.returncode, 'stdout_sha256': sha(p.stdout), 'stderr_sha256': sha(p.stderr)})
    ck(all('continue-on-error' not in s for s in steps), 'No step converts a compiler/kernel failure into success')
    ck(runsteps[-1]['if'] == 'always()', 'Artifact manifest attempted after actual failure')
    upload = steps[-1]
    ck(upload['if'] == 'always()' and upload['uses'] == 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02', 'Failure-preserving artifact upload uses accepted full SHA')
    ck(upload['with'] == {'name': 'e1191-fixed-width-026b-${{ github.run_id }}-${{ github.run_attempt }}', 'path': 'result/', 'if-no-files-found': 'error'}, 'Exact run-attempt artifact identity and full result tree')
    ck('need(os.environ.get("GITHUB_SHA") == harness_commit' in newf['source'], 'Source authentication requires actual GITHUB_SHA')
    ck('git(HARNESS, "rev-parse", "HEAD:" + row["candidate_path"]) == row["candidate_git_blob"]' in newf['source'], 'Both new source files are bound to committed Git blobs')
    ck('candidate.read_bytes() == generated.read_bytes()' in newf['source'], 'Original W96 output independently regenerated and compared')
    ck('need(not STAGE.exists() or not any(STAGE.iterdir())' in newf['source'], 'Empty staging prevents imported stale candidate objects')
    ck('"leanchecker", "-v", name' in newf['check'] and 'need("replaying " + name in out.read_text().splitlines()' in newf['check'], 'Actual target kernel replay and exact marker required')
    ck('"-j1", "-DElab.async=false", "-DwarningAsError=true", "--json"' in newf['check'], 'Strict synchronous warning-as-error compiler and audit flags')
    ck('need({entry["path"] for entry in objects} == expected_objects' in newf['check'], 'Exact native object and companion family enforced')
    ck('all(row["exit_code"] == 0 for row in commands)' in newf['check'], 'Success requires every actual setup/proof command exit zero')
    ck('Path(os.environ["GITHUB_PATH"]).open("a")' in newf['setup'], 'Authenticated Lean bin PATH persists to checker step')
    ck('STAGE.rglob("*.olean*")' in newf['artifact_manifest'] and 'copy(path, RESULT / "objects" / path.relative_to(STAGE))' in newf['artifact_manifest'], 'Genuine native payloads preserved even on later failure')
    files = [bound(p) for p in sorted(PACKET.iterdir()) if p.is_file()] + [bound(HERE / 'build_packet.py'), bound(HERE / 'source/FixedWidthLowerMass.lean'), bound(HERE / 'review/ExpectedTypesFixedWidth026b.lean')]
    report = {'schema': 'e1191-fixed-width-independent-gate-peer-review-v1', 'status': 'PASS_STATIC_GATE_REVIEW_NATIVE_EXECUTION_PENDING', 'session_id': 'sess-20261214-0607-026b', 'claim_commit': newc['CLAIM'], 'scope': 'fixed_width_low_annular_lower_mass_026b', 'checks': checks, 'check_count': len(checks), 'failed_checks': sum(not x['ok'] for x in checks), 'files': files, 'preserved_verbatim_functions': stable, 'module_graph': graph, 'counts': expected, 'shell_syntax_checks': shell_syntax, 'source_stage_review': 'New source function restricts the actual current GitHub head, immutable first10 accepted dependency rows, original deterministic extraction, complete topological imports, exact new source hashes/Git blobs/public names and independent literal contracts. It removes only unrelated modules from the old31-module gate.', 'builder_review': 'Builder is a local packet derivation script, not executed by the workflow or this review. Its actual output inventory was independently compared; no broad replacements of proof/certificate bytes occur.', 'actual_execution': {'builder_executed': False, 'gate_executed': False, 'lean_executed': False, 'workflow_started': False, 'network_accessed': False, 'remote_refs_mutated': False, 'packet_or_proof_modified': False}, 'boundaries': ['This is source/control review, not proof acceptance.', 'Actual native acceptance requires the future source-bound run and complete artifact authentication.', 'The unchanged kernel check replays each of12 target modules; it is not a fresh replay of the full Mathlib import closure.', 'Original runtime and package source pins are preserved; cached imported binaries remain within the original explicitly trusted runtime boundary.', 'Both new literal contracts concern only the claimed finite helper. RegisteredH2/root and stock verdict remain unproved/unasserted.'], 'blockers': []}
    b = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    OUT.write_bytes(b)
    print(json.dumps({'status': report['status'], 'checks': len(checks), 'failed_checks': report['failed_checks'], 'report': str(OUT), 'bytes': len(b), 'sha256': sha(b), 'git_blob': blob(b)}))

if __name__ == '__main__':
    main()
