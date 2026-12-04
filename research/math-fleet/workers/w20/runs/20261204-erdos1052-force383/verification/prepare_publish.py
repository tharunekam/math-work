"""Render this worker's immutable PR packet only from a matching official acceptance.

This command creates local files. It does not push, open, merge or retry a PR.
Usage: python3 -I prepare_publish.py RESULTS PROOF.lean OUTPUT_DIR
"""
from pathlib import Path
import argparse, base64, hashlib, json, re

ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def axiom_report(verdict, theorem):
    log = verdict['log']
    markers = list(re.finditer(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$', log))
    check(len(markers) == 1, 'missing or ambiguous final audit nonce')
    tail = log[markers[0].end():]
    check(len(re.findall(r'\bdepends? on (?:any )?axioms\b', tail)) == 1, 'missing or ambiguous axiom report after nonce')
    report = re.search(r"(?m)^'([^'\r\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])[ \t]*$", tail)
    check(report is not None and report[1] == theorem, 'final audit did not name the expected theorem')
    axioms = [name.strip() for name in report[2].split(',')] if report[2] else []
    check(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS, 'unexpected final axiom')
    return {'marker': markers[0].group(), 'theorem': theorem, 'report': report.group().rstrip(), 'axioms': sorted(axioms)}


def successful_invocation(record, argv):
    check(record['argv'] == argv and record['exit_code'] == 0 and record['timed_out'] is False,
          'unsuccessful or unexpected invocation: ' + ' '.join(argv))
    check(isinstance(record['elapsed_seconds'], (int, float)) and record['elapsed_seconds'] >= 0,
          'missing invocation duration')


def production_policy(d, hashes, formal_commit):
    files = {'production-base-policy.json', 'production-warm-policy.yml',
             'production-base-build.invocation.json', 'production-base-no-build.invocation.json'}
    if not any(name in hashes or (d/name).exists() for name in files):
        return None
    files.update({'runtime-before.json', 'runtime-after.json'})
    check(files <= hashes.keys(), 'missing checksums for production base preparation')
    policy = readj(d, 'production-base-policy.json')
    modules = ['FormalConjecturesUtil', 'FormalConjecturesForMathlib']
    check(policy['formal_commit'] == formal_commit and policy['required_public_modules'] == modules,
          'production base modules or pin differ')
    for flag in ('optional_problem_overlay', 'oma_reductions_prebuilt', 'proof_prebuilt'):
        check(policy[flag] is False, 'unexpected production base preparation: ' + flag)
    workflow = (d/'production-warm-policy.yml').read_bytes()
    git_blob = hashlib.sha1(b'blob ' + str(len(workflow)).encode() + b'\0' + workflow).hexdigest()
    check(policy['upstream_workflow_blob'] == git_blob, 'production warm-policy Git blob mismatch')
    build = readj(d, 'production-base-build.invocation.json')
    presence = readj(d, 'production-base-no-build.invocation.json')
    successful_invocation(build, ['lake', 'build', *modules])
    successful_invocation(presence, ['lake', 'build', '--no-build', *modules])
    runtime = readj(d, 'runtime-before.json')
    check(runtime == readj(d, 'runtime-after.json') and runtime['formal_commit'] == formal_commit,
          'production base dependency pins differ before and after checking')
    return {'policy': policy, 'upstream_policy_path': '.github/workflows/warm-lean-cache.yml',
            'runtime_pins': runtime, 'build': build, 'no_build_check': presence,
            'receipt_sha256': {f: hashes[f] for f in sorted(files)}}

def check(test,msg):
    if not test:raise ValueError(msg)

def sha(data):return hashlib.sha256(data).hexdigest()

def readj(d,p):return json.loads((d/p).read_text())

def build(d,src,provenance=None,cli_publisher=False):
    result=readj(d,'result.json'); verdict=readj(d,'verdict.json'); req=readj(d,'request.json')
    check(result.get('official_checked') is True and result.get('status')=='official_checked','missing accepted official result')
    check(result.get('official_checker_exit_code')==0 and result.get('official_verdict')==verdict.get('verdict')=='accepted','checker did not accept')
    check(result['github_sha']==result['evidence_commit'] and re.fullmatch('[0-9a-f]{40}',result['evidence_commit']),'evidence identity')
    check(sha((d/'verdict.json').read_bytes())==result['verdict_sha256'],'verdict hash')
    hashes = {}
    for line in (d/'SHA256SUMS').read_text().splitlines():
        expected,rel=line.split(None,1);rel=rel.lstrip(' *');p=(d/rel).resolve()
        check(rel not in hashes and p.is_relative_to(d.resolve()) and sha(p.read_bytes())==expected,'archive content hash: '+rel)
        hashes[rel] = expected
    required = {'result.json','verdict.json','request.json','proof.lean','checker-before.json','checker-after.json',
                'lint.invocation.json','lint.stdout.log','lint.stderr.log','official-check.invocation.json',
                'official-check.stdout.log','official-check.stderr.log','lean-version.stdout.log','compiler.json'}
    check(required <= hashes.keys(), 'missing checksums for required official receipts')
    digest=sha(src.read_bytes());check(result['proof_sha256']==req['proof_sha256']==hashes['proof.lean']==digest,'source mismatch')
    check(req['checker_commit']==result['checker_commit'] and req['formal_commit']==result['formal_commit'],'base/toolchain mismatch')
    target=req['target_id']; lint=req['expected_lint']; rel='proofs/'+target+'.lean'
    check(result['target_id']==target and lint['file']==rel and lint['theorem']=='OMA.solution','different theorem')
    actual_lint = readj(d, 'lint.stdout.log')
    check(actual_lint['ok'] is True and actual_lint['errors'] == [] and actual_lint['problem'] == target,
          'canonical lint rejected the target or identified another problem')
    check(all(actual_lint.get(k) == v for k, v in lint.items()) and
          all(verdict.get(k) == v for k, v in actual_lint.items()), 'official lint or verdict target mismatch')
    audit = axiom_report(verdict, 'OMA.solution')
    check(result['axioms'] == audit['axioms'], 'result axioms differ from the final official audit')
    inv=readj(d,'official-check.invocation.json')
    check(len(inv['argv']) == 4 and Path(inv['argv'][3]).name == 'verdict.json', 'checker verdict argument')
    successful_invocation(inv, ['bash', 'tools/check.sh', rel, inv['argv'][3]])
    lint_inv = readj(d, 'lint.invocation.json')
    successful_invocation(lint_inv, ['python3', '-I', 'tools/lint.py', rel, 'data/catalog.json'])
    compiler = readj(d, 'compiler.json')
    check(compiler['version'] == result['lean_version'] == (d/'lean-version.stdout.log').read_text().strip(),
          'compiler version differs between receipts')
    base_prep = production_policy(d, hashes, result['formal_commit'])
    before=readj(d,'checker-before.json');after=readj(d,'checker-after.json');check(before==after,'checker changed')
    tree=result.get('clean_submission_tree')
    if tree is not None:
        check('clean-submission-tree.json' in hashes,'missing clean tree checksum')
        check(tree==readj(d,'clean-submission-tree.json'),'clean branch record differs after checker')
        for field in ('parent','base_tree','tree'):
            check(re.fullmatch('[0-9a-f]{40}',tree[field]),'invalid clean '+field)
        check(tree['parent']==result['checker_commit'] and tree['base_tree']!=tree['tree'],'clean parent or tree mismatch')
        git_blob=hashlib.sha1(b'blob '+str(len(src.read_bytes())).encode()+b'\0'+src.read_bytes()).hexdigest()
        check(tree['only_change']=={'path':rel,'status':'A','blob':git_blob},'not the exact singleton proof patch')
        check(digest==tree['proof_sha256'] and tree['branch']=='batch/erdos1052-force383-w20','clean branch source or name mismatch')

    urls='https://github.com/tharunekam/math-work/actions/runs/'+str(int(result['github_run_id']))
    title='[batch] Erdős 1052: force 383 in the residual prime support'
    body=f"""Solves the registered step `{target}` with the canonical hypotheses and conclusion unchanged.

If 383 is absent, the upstream reduction leaves two cases according to whether 281 occurs. In each case a minimum residual prime gives a finite divisibility branch. The terminal-prime product bounds exclude the two initial states; the remaining small-prime argument gives the bound 414 for every other member except 127 and 383.

The sole submission file is `{rel}`, SHA-256 `{digest}`. Its `OMA.solution` declaration has exact type `{lint['target']}`.

**Verification:** [full official checker receipt]({urls}), evidence commit `{result['evidence_commit']}`, checker base `{result['checker_commit']}`, Formal Conjectures `{result['formal_commit']}`, {result['lean_version']}. Canonical lint and `bash tools/check.sh {rel} <verdict.json>` passed; checker exit 0 and verdict `accepted`. Reported axioms: {', '.join(result['axioms']) or 'none'}.

This closes the stated reduction step of Erdős 1052; it does not claim the parent conjecture or prize.
"""
    pre=next(p for p in req['prerequisites'] if p['path']==lint['prerequisite'])
    manifest={'target_id':target,'relative_path':rel,'source_sha256':digest,'official_run':urls,'official_evidence_commit':result['evidence_commit'],'checker_base':result['checker_commit'],'formal_commit':result['formal_commit'],'immediate_prerequisite':pre,'target_type':lint['target'],'axioms':result['axioms'],'pr_target':'lefttosolve2/open-math-agents:main','pr_title':title,'publication_state':'VERIFIED_PACKET_NOT_SUBMITTED'}
    manifest.update(lean_version=compiler['version'], compiler=compiler, checker_invocation=inv, lint_invocation=lint_inv,
                    official_run_attempt=result.get('github_run_attempt'), final_axiom_report=audit,
                    official_outputs={'verdict': verdict, 'lint': actual_lint,
                                      'checker_stdout': (d/'official-check.stdout.log').read_text(),
                                      'checker_stderr': (d/'official-check.stderr.log').read_text(),
                                      'lint_stderr': (d/'lint.stderr.log').read_text()},
                    receipt_sha256={'SHA256SUMS': sha((d/'SHA256SUMS').read_bytes()),
                                    **{name: hashes[name] for name in sorted(required)}})
    for name in ('clean-submission-tree.json', 'official-resource-scope.json', 'checker-environment.json',
                 'runtime-before.json', 'runtime-after.json'):
        if name in hashes:
            manifest['receipt_sha256'][name] = hashes[name]
    if base_prep is not None:
        manifest['production_base_preparation'] = base_prep
    if tree is not None:
        if provenance is None:
            check(cli_publisher,'a direct publication needs the prepared fork commit receipt')
            manifest['publication_state']='READY_FOR_PUBLISH'
            manifest['publisher_next_action']='Create the one-file commit on the verified parent, confirm its tree matches checked_submission_tree, then push the branch and create the batch PR.'
        else:
            prov=json.loads(provenance.read_text()); gitcheck=prov['verification']; obj=base64.b64decode(prov['commit_object_base64'],validate=True)
            commit=hashlib.sha1(b'commit '+str(len(obj)).encode()+b'\0'+obj).hexdigest()
            header=obj.split(b'\n\n',1)[0].splitlines()
            check(prov['status']=='PREPARED_COMMIT_PROVENANCE_VERIFIED' and commit==gitcheck['head'],'fork commit identity')
            check(header[0]==('tree '+tree['tree']).encode() and [v.decode()[7:] for v in header if v.startswith(b'parent ')]==[tree['parent']],'fork parent or tree mismatch')
            check(gitcheck['changed_paths']==1 and gitcheck['mode']=='100644' and gitcheck['path']==rel and gitcheck['git_blob']==tree['only_change']['blob'],'fork patch differs from checked proof')
            check(gitcheck['bytes']==len(src.read_bytes()) and gitcheck['sha256']==digest,'fork content differs from checked source')
            manifest['verified_fork_commit']=commit
        manifest['checked_submission_tree']=tree
        body+=f"\nThe clean submission branch was verified at parent `{tree['parent']}` with tree `{tree['tree']}`; its only change is the proof file above.\n"
    return title,body,manifest

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('receipt',type=Path);a.add_argument('proof',type=Path);a.add_argument('output',type=Path);a.add_argument('--commit-provenance',type=Path);a.add_argument('--cli-publisher',action='store_true');args=a.parse_args()
    title,body,manifest=build(args.receipt,args.proof,args.commit_provenance,args.cli_publisher)
    args.output.mkdir(parents=True,exist_ok=True)
    for name,data in [('pr-title.txt',title+'\n'),('pr-body.md',body),('publication-manifest.json',json.dumps(manifest,indent=2)+'\n')]:
        (args.output/name).write_text(data)
