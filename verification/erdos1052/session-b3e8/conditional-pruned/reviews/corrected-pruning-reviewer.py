#!/usr/bin/env python3
"""Independent reversible-pruning and separate gate review; no Lean execution."""
import ast
import hashlib
import json
import re
import subprocess
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PEER = ROOT / 'h3-work/runtime_review/pruned_review'
BASE = ROOT / 'h3-work/conditional-independent-review-b3e8'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def bind(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def mask_comments(text):
    """Independent nested-comment/string masking; retain all source newlines."""
    out = list(text)
    i, depth, quoted = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i:i+2] = '  '; depth += 1; i += 2
            elif text.startswith('-/', i):
                out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif quoted:
            if text[i] == '\\':
                out[i] = ' '
                if i + 1 < len(text) and text[i+1] != '\n': out[i+1] = ' '
                i += 2
            else:
                if text[i] == '"': quoted = False
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0: end = len(text)
            out[i:end] = ' ' * (end-i); i = end
        elif text.startswith('/-', i):
            out[i:i+2] = '  '; depth = 1; i += 2
        elif text[i] == '"':
            out[i] = ' '; quoted = True; i += 1
        else:
            i += 1
    require(not depth and not quoted, 'balanced source comments/strings')
    return ''.join(out)


def match_one(pattern, text, label):
    matches = re.findall(pattern, text, re.M | re.S)
    require(len(matches) == 1, 'unique source occurrence: ' + label)
    return matches[0]


def main():
    original_path = ROOT / 'h3-inputs/H3Prefix0366.lean'
    base_path = BASE / 'H3ConditionalSuffixB3e8.lean'
    graph_path = ROOT / 'h3-work/glue-result-49236918837/dependencies/constant-dependencies.json'
    parser_path = ROOT / 'math-work/verification/erdos1052/session-b3e8/pruning/analyze.cjs'
    source_paths = {
        'prefix': original_path, 'base': base_path,
        'graph': graph_path, 'parser': parser_path,
    }
    original, base = original_path.read_bytes(), base_path.read_bytes()
    delta_bytes = (PEER / 'candidate-manifest.json').read_bytes()
    delta = json.loads(delta_bytes)
    source_review_bytes = (PEER / 'corrected-source-review.json').read_bytes()
    source_review = json.loads(source_review_bytes)
    candidate = (PEER / 'H3PrunedConditionalB3e8.lean').read_bytes()
    selector = (PEER / 'select_pruned.cjs').read_bytes()
    require(bind(selector)['git_blob'] == '643245bd59b9d6ec809126ee4183930938341e59', 'selector pin')
    require(bind(delta_bytes)['git_blob'] == 'f8a3a8b602060f9328d2ccad3120b1eddbfea5f0', 'delta pin')
    require(bind(source_review_bytes)['git_blob'] == '5c1ddb8d41722a3098e126a6bc7a9d260161599b', 'review pin')
    require(bind(candidate)['git_blob'] == 'e09a5604247a01fb247f96556a6fc6f68c1eef11', 'candidate pin')
    for role, path in source_paths.items():
        require(bind(path.read_bytes()) == source_review['inputs'][role], 'pinned source input ' + role)

    # Reproduce in an owned directory, with actual exits and exact byte comparison.
    reproduced = HERE / 'reproduced'
    reproduced.mkdir(exist_ok=True)
    argv = ['node', str(PEER / 'select_pruned.cjs')]
    for role, path in source_paths.items(): argv += ['--' + role, str(path)]
    outputs = {'output': 'H3PrunedConditionalB3e8.lean', 'manifest': 'candidate-manifest.json',
               'report': 'corrected-source-review.json'}
    for role, name in outputs.items(): argv += ['--' + role, str(reproduced / name)]
    process = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
    (HERE / 'selector.stdout').write_bytes(process.stdout)
    (HERE / 'selector.stderr').write_bytes(process.stderr)
    require(process.returncode == 0 and not process.stderr, 'selector reproduction exit0, clean stderr')
    for name in outputs.values():
        require((reproduced / name).read_bytes() == (PEER / name).read_bytes(), 'exact reproduced file ' + name)

    # Reapply all deletions independently using byte coordinates and exact source spans.
    inverse = candidate
    for item in reversed(delta['removals']):
        data = item['removed_text'].encode()
        require(len(data) == item['bytes'] and bind(data)['sha256'] == item['sha256'], 'removed span binding')
        require(original[item['original_byte_start']:item['original_byte_end']] == data, 'exact original byte span')
        pos = item['candidate_byte_position_at_removal']
        require(0 <= pos <= len(inverse), 'inverse byte offset')
        inverse = inverse[:pos] + data + inverse[pos:]
    require(inverse == base, 'independent inverse yields original factored base')
    replay = base
    original_end = 0
    for item in delta['removals']:
        require(item['original_byte_start'] >= original_end, 'ordered nonoverlapping original deletions')
        original_end = item['original_byte_end']
        data = item['removed_text'].encode()
        require(replay.count(data) == 1, 'one exact deletion span')
        pos = replay.index(data)
        require(pos == item['candidate_byte_position_at_removal'], 'independent deletion offset')
        replay = replay[:pos] + replay[pos+len(data):]
        masked = mask_comments(data.decode()).strip()
        masked = re.sub(r'\A(?:set_option[^\n]*\bin\s*\n)+', '', masked)
        command = re.match(r'(?:(?:private|protected|noncomputable)\s+)*(def|theorem|lemma|abbrev)\s+(\S+)', masked)
        require(command is not None, 'deletion starts with eligible declaration, optionally scoped options')
        require(command[2].split('.')[-1] == item['name'].split('.')[-1], 'named deleted declaration')
        require(not re.search(r'^(?:namespace|section|end|instance|structure|inductive|attribute|@\[)', masked, re.M),
                'no namespace, instance, structure or attribute removed')
    require(replay == candidate, 'independently applied deletions yield exact candidate')
    require(len(delta['removals']) == 40 and len(base)-len(candidate) == 20408 and len(candidate) == 465215,
            'exact deletion and source-size accounting')

    # The graph is advisory: its seven numeric proof-body differences require a fresh source gate.
    graph = json.loads(graph_path.read_bytes())
    require(not graph['missing_constants'] and all(not r['missing_constants'] for r in graph['roots']), 'complete graph')
    normalize = lambda n: re.sub(r'^_private\.(?:PureNumericDefault|H3SemanticTailB3e8|IndexedRowsB3e8)\.\d+\.', '', n)
    reachable = {normalize(n) for root in graph['roots'] for n in root['reachable_constants']}
    require(len(reachable) == 14535, 'full reachable set, not filtered relevant_constants')
    code = mask_comments(candidate.decode())
    for item in delta['removals']:
        name = item['name']
        require(not any(n == name or n.startswith(name + '.') for n in reachable), 'no reachable removed declaration or descendant')
        leaf = name.split('.')[-1]
        require(re.search(r'(?<![\w\'])' + re.escape(leaf) + r'(?![\w\'])', code) is None,
                'no surviving lexical reference to removed leaf ' + leaf)
    expected_restored = {'OrdinaryProduct.' + n for n in ['known','spent','labels','removePrime','strip','conditions','initial','from_registered']}
    require(set(source_review['restored_by_full_reachability']) == expected_restored, 'all eight filtered-out dependencies retained')
    require(all(any(n == name or n.startswith(name + '.') for n in reachable) for name in expected_restored), 'all eight reached in full graph')
    require('WitegStripSupport.outside_dvd' in {r['name'] for r in source_review['restored_for_surviving_source']}, 'source elaboration helper retained')

    # Compare retained literal source blocks; names and signatures remain unchanged.
    original_text, base_text, candidate_text = original.decode(), base.decode(), candidate.decode()
    tables = lambda text: re.findall(r'^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]', text, re.M)
    require(len(tables(base_text)) == 24 and tables(base_text) == tables(candidate_text), 'all factored tables byte-identical')
    patterns = {
        'ordinaryRows': r'(^def ordinaryRows : List Nat := \[[^\]]*\])',
        'sixHoleRows': r'(^def sixHoleRows : List Nat := \[[^\]]*\])',
        'RowsClosed': r'(^def RowsClosed : Prop :=.*?)(?=\n(?:def|theorem|end)\b)',
        'row_counts': r'(^theorem row_counts[^\n]*\n)',
        'registered_of_rows': r'(^theorem registered_of_rows.*?\nend WitegRejectedCover)',
    }
    for label, pattern in patterns.items():
        require(match_one(pattern, original_text, label) == match_one(pattern, base_text, label) ==
                match_one(pattern, candidate_text, label), 'exact original retained source ' + label)
    require(candidate_text.split('namespace', 1)[0] == base_text.split('namespace', 1)[0], 'header/imports/attribution retained')

    # Review all new gate bytes and unchanged proof controls against the reviewed base gate.
    driver = (BASE / 'documented/pruned-check.py').read_bytes()
    manifest_bytes = (BASE / 'documented/pruned-gate-manifest.json').read_bytes()
    workflow_bytes = (HERE / 'workflow.yml').read_bytes()
    contract = (HERE / 'PrunedConditionalContractDocumentedB3e8.lean').read_bytes()
    manifest = json.loads(manifest_bytes)
    require(bind(driver)['git_blob'] == '7b841735ab9a24d6ff4cd943e0330eb369cf82c3', 'driver pin')
    require(bind(manifest_bytes)['git_blob'] == '61bb40023e9cb152f412a7de971c3e99aa3fc452', 'gate manifest pin')
    require(bind(workflow_bytes)['git_blob'] == 'f21178d58e5db92c10d89d04e079b4e2909c269b', 'workflow pin')
    package = {'check.py': driver, 'H3PrunedConditionalB3e8.lean': candidate, 'select_pruned.cjs': selector,
               'candidate-manifest.json': delta_bytes, 'source-review.json': source_review_bytes,
               'PrunedConditionalContractB3e8.lean': contract}
    require(set(package) == set(manifest['package_files']), 'complete package binding')
    for name, data in package.items(): require(bind(data) == manifest['package_files'][name], 'exact package bytes ' + name)
    require(bind(workflow_bytes)['sha256'] == manifest['workflow_sha256'], 'workflow SHA256')
    prior_manifest = json.loads((BASE / 'gate-manifest.json').read_bytes())
    for key in ['upstream_commit','formal_commit','mathlib_commit','lean_version','lean_commit','lean_url',
                'lean_archive_sha256','required_type','required_module','upstream_inputs','generation_inputs',
                'strict_compile_flags','mathlib_memory_policy','compile_and_kernel_timeout_seconds']:
        require(manifest[key] == prior_manifest[key], 'unchanged canonical/runtime/proof setting ' + key)
    baseline_blobs = {}
    for role, binding in manifest['baseline_inputs'].items():
        ref = manifest['baseline_commit'] + ':' + binding['path']
        sha = subprocess.check_output(['git','-C',str(ROOT/'math-work'),'rev-parse',ref],text=True).strip()
        require(sha == binding['git_blob'], 'baseline commit/path binding ' + role)
        baseline_blobs[role] = sha
    tree = ast.parse(driver)
    prior_tree = ast.parse((BASE / 'gate-check.py').read_bytes())
    funcs = {n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    prior_funcs = {n.name:n for n in prior_tree.body if isinstance(n,ast.FunctionDef)}
    require(set(funcs) == set(prior_funcs), 'same driver operation set')
    unchanged = []
    for name in funcs.keys() - {'source','install','check','collect'}:
        require(ast.dump(funcs[name]) == ast.dump(prior_funcs[name]), 'unchanged control function ' + name)
        unchanged.append(name)
    def normalized_function(name):
        s = ast.get_source_segment((BASE / 'gate-check.py').read_bytes().decode(), prior_funcs[name])
        s = s.replace('conditional-suffix','conditional-pruned').replace('CONDITIONAL_SUFFIX','PRUNED_CONDITIONAL')
        s = s.replace('ConditionalSuffixContractB3e8','PrunedConditionalContractB3e8')
        if name == 'collect': s = s.replace('".py", ".yml"', '".py", ".cjs", ".yml"')
        return ast.parse(s).body[0]
    for name in ['install','collect']:
        require(ast.dump(funcs[name]) == ast.dump(normalized_function(name)), 'unchanged normalized function ' + name)
    selected = [n for n in tree.body if
        (isinstance(n,ast.FunctionDef) and n.name in {'need','literal_contract'}) or
        (isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in
            {'TABLES','COUNTS','CONTRACT_NAMESPACE','CONTRACT_HEADER'} for t in n.targets))]
    env = {'hashlib':hashlib,'re':re}
    exec(compile(ast.Module(body=selected,type_ignores=[]),'<isolated original-literal builder>','exec'),env)
    reconstructed, literal_records, audits = env['literal_contract'](original)
    require(reconstructed == contract, 'actual isolated original-literal contract reconstruction')
    prior_contract = (BASE / 'documented/ConditionalSuffixContractB3e8.lean').read_bytes().decode()
    expected_contract = prior_contract.replace('H3ConditionalSuffixB3e8','H3PrunedConditionalB3e8').replace(
        'E1052H3B3e8.ConditionalSuffixContract','E1052H3B3e8.PrunedConditionalContract').encode()
    require(contract == expected_contract, 'only contract import and namespace renamed')
    require(len(literal_records) == 24 and sum(r['length'] for r in literal_records) == 922, 'all original literal targets')
    for module in manifest['compile_order']:
        source_audits = [x.removeprefix('#print axioms ') for x in package[module+'.lean'].decode().splitlines() if x.startswith('#print axioms ')]
        require(source_audits == manifest['required_axiom_reports'][module], 'all source-bound audit names')
    require(len(audits) == 27 and sum(map(len,manifest['required_axiom_reports'].values())) == 32, '32 exact audits')

    workflow = yaml.load(workflow_bytes,Loader=yaml.BaseLoader)
    require(set(workflow['on']) == {'push'} and workflow['on']['push']['branches'] == [manifest['branch']], 'owned push-only event')
    require(set(workflow['on']['push']['paths']) == {manifest['workflow_path'],manifest['package_path']+'/gate-manifest.json',
        *[manifest['package_path']+'/'+n for n in package]}, 'isolated pruning trigger paths')
    require(workflow['permissions'] == {'contents':'read'} and workflow['concurrency']['cancel-in-progress'] == 'false', 'read-only noncancelling workflow')
    steps = workflow['jobs']['conditional-prefix']['steps']
    for step in steps:
        if 'run' in step and not step['run'].endswith(' collect'):
            require('continue-on-error' not in step, 'proof stages cannot ignore errors')
        if step.get('uses','').startswith('actions/checkout@'):
            require(step['uses'] == 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262' and
                    step['with']['persist-credentials'] == 'false', 'pinned read-only checkout')
    collectors = [s for s in steps if s.get('run','').endswith(' collect')]
    require(len(collectors) == 1 and collectors[0]['if'] == 'always()' and collectors[0]['continue-on-error'] == 'true', 'transport isolated from acceptance')
    require(steps[-1]['if'] == 'always()' and steps[-1]['uses'] == 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02', 'full artifacts always retained')
    report = {
        'schema':'e1052-corrected-pruned-prefix-independent-review-v1', 'reviewer':'/root/audit_prs',
        'session_id':'sess-20261214-0606-b3e8', 'status':'SOURCE_AND_GATE_REVIEW_PASSED_ACTUAL_PRUNED_LEAN_GATE_PENDING',
        'original':bind(original),'base':bind(base),'candidate':bind(candidate),'selector':bind(selector),
        'delta':bind(delta_bytes),'source_review':bind(source_review_bytes),'driver':bind(driver),
        'manifest':bind(manifest_bytes),'workflow':bind(workflow_bytes),'literal_contract':bind(contract),
        'docstring_only_repair_review_git_blob':'7956997a54dfaf170ee4edac9c92ba2ccd074c7a',
        'actual_selector_reproduction':{'argv':argv,'exit_code':process.returncode,'stdout':bind(process.stdout),'stderr':bind(process.stderr)},
        'source_checks':{'exact_inverse_to_base':True,'exact_reapplication_from_original_spans':True,
            'only_40_complete_named_declarations_and_attached_docs_options_removed':True,'bytes_removed':20408,
            'original_header_and_attribution_retained':True,'original_RowsClosed_and_registered_type_body_retained':True,
            'original_row_lists_counts_and_all24_factored_tables_retained':True,
            'full_reachable_constants':len(reachable),'removed_constant_or_descendant_reachable':False,
            'remaining_lexical_references_to_removed_names':0,'eight_OrdinaryProduct_dependencies_retained':True,
            'source_required_outside_dvd_retained':True,'headroom_to524288':524288-len(candidate)},
        'graph_limitation':source_review['graph_provenance'], 'baseline_path_commit_bindings':baseline_blobs,
        'gate_checks':{'all_package_pins_match':True,'Python_AST_and_workflow_YAML_valid':True,
            'functions_AST_identical_to_reviewed_base_gate':sorted(unchanged),
            'compiler_install_only_archive_basename_changed':True,
            'chunk_transport_only_schema_markers_contract_name_and_cjs_selection_changed':True,
            'prior_independent_transport_review_git_blob':'e0457723198c0c8f9885c8a680197fd300926f18',
            'contract_reconstructed_byte_identically_from_original':True,'original_literal_values':922,
            'original_literal_tables':24,'required_named_axiom_reports':32,
            'source_stage_independently_regenerates_and_reverses_both_transformations':True,
            'fresh_pruned_compile_and_kernel_required':True,'no_verdict_inheritance':True,
            'actual1200_second_wrapper_retained':True,'historical_noM_Mathlib_policy_retained':True,
            'strict_single_thread_sync_warningAsError_flags_retained':True,
            'unconditional_full_artifacts_and_bounded_log_transport_retained':True},
        'Lean_commands_run':0,'concrete_row_closures_supplied':0,'original_RowsClosed_assumption_retained':True,
        'full_H3_proof':False,'stock_verdict':None,'ref_writes':0,
    }
    (HERE/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ['status','candidate','driver','manifest','workflow','literal_contract','Lean_commands_run']},indent=2))


if __name__ == '__main__':
    main()
