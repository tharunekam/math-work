#!/usr/bin/env python3
"""Independent read-only review of the frozen four-leaf Group657 gate."""
import ast
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import yaml

ROOT = Path(__file__).resolve().parent.parent.parent
OUT = Path(__file__).resolve().parent
GATE = ROOT / 'audit/group657-gate-df99'
BASE = GATE / 'baseline'
WORK = ROOT / 'e107'
UPSTREAM_REPO = ROOT / 'open-math-agents'
SOURCE = 'e7bf28bb9255e99bf4d62338e1addb9124ac228d'
CLAIM = '6f2b26ae6b8ac036ea79c675fb952be67cda6e81'
PEER = 'e97e6dd4e16a76ac136ac6230a71d93c551d29cd'
UPSTREAM = 'da51d4458a976a62ad5e55c6beb445ecf0820e9d'
LINT_UPSTREAM = 'e0cfb9bcffad8152b98f78575076cb4d168872e7'
PINS = {
    'check.py': '94bb2ca5e5908a71d47a060a5507ca7fe396b8c9f5887f9758adc7a8e7263deb',
    'request.json': 'b6e508158352b014bf8a05d57ea1a74fad7affbb6c97cac3c926f3cd5c865f38',
    'e107-packet-group657-df99.yml': '5c1c1062832ee9930f2118441f19bf6ceaadde3412ce5ce64e1d05f19e3d47fe',
}
BASE_PINS = {
    'check.py': '324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66',
    'request.json': '69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58',
    'e107-packet-group256-8738.yml': '825f7335a66805fffbf09728a8a4e21dbbdec113ed2d5fc3ad2e5765c8adef42',
}

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def pin(row):
    return {k: row[k] for k in ('bytes', 'sha256', 'git_blob')}

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args], env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))

def load(path):
    return json.loads(path.read_bytes())

def main():
    checks = []
    report = {'schema': 'group657-independent-final-review-v1', 'reviewer_session': 'sess-20261214-0410-df99',
              'source_commit': SOURCE, 'claim_commit': CLAIM, 'upstream_commit': UPSTREAM, 'peer_quadrant_commit': PEER,
              'started_utc': dt.datetime.now(dt.timezone.utc).isoformat(), 'checks': checks,
              'new_lean_execution': False, 'duplicate_lint_execution': False, 'workflow_activated': False,
              'canonical_acceptance_claimed': False, 'group657_proved': False}
    def check(label, condition, detail=None):
        checks.append({'check': label, 'passed': bool(condition), 'detail': detail})
        if not condition:
            raise AssertionError(label)
    try:
        raw = {n: (GATE/n).read_bytes() for n in PINS}
        before = {n: (BASE/n).read_bytes() for n in BASE_PINS}
        for label, values, expected in [('final', raw, PINS), ('actual four-leaf baseline', before, BASE_PINS)]:
            for name, data in values.items():
                check(label + ' immutable file: ' + name, identity(data)['sha256'] == expected[name])
        report['manifest'] = {n: identity(b) for n, b in raw.items()}
        report['baseline_manifest'] = {n: identity(b) for n, b in before.items()}
        provenance = load(GATE/'baseline-provenance.json')
        for row in provenance['inputs']:
            check('baseline actual Git provenance: ' + row['prepared_path'],
                  identity(git(WORK, 'show', row['source_commit'] + ':' + row['source_path'])) == pin(row)
                  == identity((GATE/row['prepared_path']).read_bytes()))
        req, old = json.loads(raw['request.json']), json.loads(before['request.json'])
        check('enabled exact session, claim and committed source binding', req['schema'] == 'e107-group657-stock-native-v1'
              and req['enabled'] is True and req['session'] == 'sess-20261214-0410-df99'
              and req['claim_commit'] == CLAIM and req['provenance']['source_commit'] == SOURCE
              and req['provenance']['source_binding_status'] == 'IMMUTABLE')
        check('claim is ancestor of actual source checkpoint', subprocess.run(
            ['git', '-C', str(WORK), 'merge-base', '--is-ancestor', CLAIM, SOURCE], capture_output=True).returncode == 0)
        check('owned claim explicitly preserved at source commit', b'e107_group657_exact_closure_df99' in git(WORK, 'show', SOURCE+':SWARM_STATE.md'))
        for key in ('runtime', 'canonical', 'execution', 'proof_source_cap_bytes'):
            check('critical original policy unchanged: ' + key, req[key] == old[key])
        check('read-only peer Root stage and original public contract unchanged', req['stages'][0] == old['stages'][0])
        root_prov = req['provenance']['root_compatibility']
        quad_prov = req['provenance']['third_quadrant']
        check('peer Root provenance retained', root_prov['owner_session'] == 'sess-20261214-0409-8f15'
              and root_prov['source_commit'] == 'ae6d33ac2615c421cf86405e6ba7f2945247c779'
              and root_prov['source_path'] == 'lemmas/E107Session8f15/Root.lean'
              and root_prov['acceptance_claimed_by_preparation'] is False)
        check('actual separately owned third quadrant bound', quad_prov['owner_session'] == 'sess-20261214-0409-8738'
              and quad_prov['source_commit'] == PEER and quad_prov['status'] == 'IMMUTABLE_SOURCE_REVIEWED'
              and quad_prov['source_path'] == 'lemmas/E107Session8738/PacketGroups/Group512/Quadrant.lean'
              and quad_prov['acceptance_claimed_by_preparation'] is False)
        check('latest upstream selected and 103 actual trusted pins unchanged', req['upstream']['commit'] == UPSTREAM
              and req['upstream']['trusted_files'] == old['upstream']['trusted_files']
              and len(req['upstream']['trusted_files']) == 103)
        check('complete trusted tools tree identical', req['upstream']['tools_tree'] == old['upstream']['tools_tree']
              == git(UPSTREAM_REPO, 'rev-parse', UPSTREAM+':tools').decode().strip()
              == git(UPSTREAM_REPO, 'rev-parse', LINT_UPSTREAM+':tools').decode().strip())
        check('actual prior-to-current tools/data difference empty', git(UPSTREAM_REPO, 'diff', LINT_UPSTREAM, UPSTREAM, '--', 'tools', 'data') == b'')
        trusted = req['upstream']['trusted_files'] + req['canonical']
        check('109 distinct trusted tool/data/canonical inputs', len(trusted) == len({r['path'] for r in trusted}) == 109)
        for row in trusted:
            check('actual immutable current input: ' + row['path'], identity(git(UPSTREAM_REPO, 'show', UPSTREAM+':'+row['path'])) == pin(row))
        catalog = json.loads(git(UPSTREAM_REPO, 'show', UPSTREAM+':data/catalog.json'))
        check('actual current catalog binds exact runtime', catalog['meta']['upstreamCommit'] == req['runtime']['commit']
              == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
              and req['runtime']['lean_release'] == '4.33.1'
              and req['runtime']['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474')
        stages, validation, audits = req['stages'], req['validation_sources'], req['audits']
        sources = stages + validation
        check('seven original stock stages and literal premise inventory', [r['id'] for r in stages]
              == ['root', 'quadrant', 'intermediate', 'leaf23', 'leaf24', 'leaf25', 'leaf26']
              and [r['expected']['type'] for r in stages] == ['reduction']*3 + ['step']*4
              and [r['hypothesis_count'] for r in stages] == [4,3,4,0,0,0,0])
        check('five separate native validation roles', [r['id'] for r in validation] == ['wrapper23','wrapper24','wrapper25','wrapper26','close_group'])
        check('all seven proposed submission paths absent at actual current upstream',
              git(UPSTREAM_REPO, 'ls-tree', '-r', UPSTREAM, '--', *[r['path'] for r in stages]) == b'')
        source_bytes = {}
        for row in sources:
            data = git(WORK, 'show', SOURCE+':'+row['source_path']); source_bytes[row['id']] = data
            check('actual committed source pin: ' + row['id'], identity(data) == pin(row))
            check('literal imports: ' + row['id'], re.findall(rb'^import ([A-Za-z0-9_.]+)\s*$', data, re.M) == [m.encode() for m in row['imports']])
            check('source cap: ' + row['id'], len(data) <= req['proof_source_cap_bytes'] == 524288)
        check('actual Root source identity equals separately committed peer source', source_bytes['root']
              == git(WORK, 'show', root_prov['source_commit']+':'+root_prov['source_path'])
              and identity(source_bytes['root']) == root_prov['identity'])
        check('actual quadrant identity equals separately committed peer source', source_bytes['quadrant']
              == git(WORK, 'show', PEER+':'+quad_prov['source_path']))
        originals = {}
        for row in req['provenance']['original_sources']:
            data = git(WORK, 'show', req['provenance']['original_packet_commit']+':'+row['source_path'])
            originals[row['id']] = data
            check('actual original packet identity: ' + row['id'], identity(data) == pin(row))
        for current, original in [('quadrant','reduction08'),('intermediate','reduction10')]+[(f'leaf{i}',f'leaf{i}') for i in range(23,27)]:
            data = originals[original]; location = data.index(b'/-')+2
            check('complete original source one-marker inverse: ' + current, source_bytes[current] == data[:location]+b'!'+data[location:])
        for leaf, wrapper in zip(stages[3:], validation[:4]):
            opening = ('namespace '+wrapper['namespace']+'\n\n').encode(); ending = ('\nend '+wrapper['namespace']+'\n').encode()
            a, b = source_bytes[leaf['id']], source_bytes[wrapper['id']]
            check('complete original namespace inverse: ' + wrapper['id'], b.count(opening) == 1 and b.endswith(ending)
                  and b[:-len(ending)].replace(opening,b'',1) == a and len(b)-len(a) == 64)
            check('wrapper retains exact original sibling target: ' + wrapper['id'], wrapper['target'] == leaf['expected']['target'])
        qns = stages[1]['expected']['theorem'].removesuffix('.main'); target = qns+'.H2'
        check('original third-quadrant H2 and no added premise', target == 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H2'
              and stages[2]['expected']['target'] == validation[-1]['target'] == target and validation[-1]['hypothesis_count'] == 0)
        check('actual original third-quadrant H2 range exact', 'def H2 : Prop := ∀ i : Nat, 657 ≤ i → i < 716 → RawRefuted i'.encode() in source_bytes['quadrant'])
        closure = ('theorem closed : '+target+' :=\n  '+stages[2]['expected']['theorem']+'\n'
                   + ''.join('    '+r['theorem']+'\n' for r in validation[:4])).encode()
        check('closure exactly applies original reducer to four original solutions', closure in source_bytes['close_group']
              and len(re.findall(rb'^theorem ',source_bytes['close_group'],re.M)) == 1
              and b'namespace E107Group657Df99\n' in source_bytes['close_group']
              and b'set_option autoImplicit false\nset_option relaxedAutoImplicit false\n' in source_bytes['close_group'])
        for stage, bounds in zip(stages[3:],[(657,671),(671,682),(682,702),(702,716)]):
            cases = [int(x) for x in re.findall(rb'\.trace_start ([0-9]+) table',source_bytes[stage['id']])]
            check('exact ordered original finite certificate interval: '+stage['id'], cases == list(range(*bounds)))
        for stage in stages[1:]:
            if stage['expected']['type'] == 'reduction':
                declaration = 'theorem main : '+' → '.join([f'H{i}' for i in range(1,stage['hypothesis_count']+1)]+[stage['expected']['target']])+' := by'
            else: declaration = 'theorem OMA.solution : '+stage['expected']['target']+' := by'
            check('actual exact original theorem declaration: '+stage['id'], declaration.encode() in source_bytes[stage['id']])
        counts = {'stock_stages':len(stages),'native_compiler_kernel_pairs':len(sources)+len(audits),
                  'exact_type_examples':sum(len(r['examples']) for r in audits),'ordered_axiom_reports':sum(len(r['axiom_names']) for r in audits)}
        counts['raw_commands'] = counts['stock_stages']+2*counts['native_compiler_kernel_pairs']
        check('complete original four-leaf inventory 7/17/21/37/41',list(counts.values()) == [7,17,21,37,41]);report['required_counts']=counts
        def exact_type(stage):
            ns=stage['expected']['theorem'].removesuffix('.main')
            return ' → '.join([ns+'.H'+str(i) for i in range(1,stage['hypothesis_count']+1)]+[stage['expected']['target']])
        rootns=stages[0]['expected']['theorem'].removesuffix('.main')
        names=[rootns+'.'+n for n in ('main','refuted_iff_raw','trace_start','trace_extend','trace_finalize')]+[r['expected']['theorem'] for r in stages[1:3]]
        for leaf,audit in zip(stages[3:],audits[:4]):
            examples=[{'type':exact_type(r),'term':r['expected']['theorem']} for r in stages[:3]]+[{'type':leaf['expected']['target'],'term':'OMA.solution'}]
            check('isolated original type and ordered axiom audit: '+leaf['id'], audit['id']==leaf['id'] and audit['imports']==[leaf['module']]
                  and audit['examples']==examples and audit['axiom_names']==names+['OMA.solution'])
        check('combined exact type and ordered axiom audit',audits[-1]['id']=='combined' and audits[-1]['imports']==[validation[-1]['module']]
              and audits[-1]['examples']==[{'type':r['target'],'term':r['theorem']} for r in validation]
              and audits[-1]['axiom_names']==[r['theorem'] for r in validation])
        substitutions=[('Group256','Group657'),('group256','group657'),('sess-20261214-0409-8738','sess-20261214-0410-df99')]
        substitutions += [(prefix+f'{i:02d}',prefix+str(j)) for prefix in ('leaf','wrapper','Leaf') for i,j in zip(range(6,10),range(23,27))]
        substitutions += [('_8738','_Df99'),('E107Group657CloseGroup8738','E107Group657CloseDf99'),('E107Group657_Df99.closed','E107Group657Df99.closed'),
                          ('[4, 4, 4, 0, 0, 0, 0]','[4, 3, 4, 0, 0, 0, 0]'),('quadrant.H1 composition','quadrant.H2 composition'),('Only cases256 through365 close','Only cases657 through715 close')]
        expected=before['check.py'].decode()
        for a,b in substitutions: expected=expected.replace(a,b)
        check('entire executable driver is only exact four-leaf scope substitution',raw['check.py'].decode()==expected)
        helpers=lambda data:{n.name:ast.dump(n) for n in ast.walk(ast.parse(data)) if isinstance(n,ast.FunctionDef) and n.name!='main'}
        check('all 17 actual helper ASTs remain identical',helpers(raw['check.py'])==helpers(before['check.py']) and len(helpers(raw['check.py']))==17)
        report['unchanged_helpers']=sorted(helpers(raw['check.py']));report['complete_driver_scope_substitutions']=substitutions
        driver=raw['check.py'].decode()
        controls=['need("OMA guard: ok" in log and len(markers) == 1', 'reports[0].start() > log.index(markers[0])',
                  'need(set(used) <= ALLOWED', 'need(set(axioms) <= ALLOWED', 'need(not build.exists()',
                  'stock candidate objects are never reused', 'need(record["objects"] == sidecars(primary)',
                  'need(snapshot() == summary["inputs_before"]', '"root_problem_proved": False',
                  '"all_990_canonical_leaves_proved": False', '"publication_performed": False',
                  '"runtime-before"', '"runtime-after"', '"SHA256SUMS"']
        for fragment in controls: check('preserved explicit gate control: '+fragment,fragment in driver)
        assignments={n.targets[0].id:n.value for n in ast.parse(driver).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
        check('strict compiler flags and exactly standard allowed axioms',ast.literal_eval(assignments['STRICT_FLAGS'])==req['execution']['strict_compiler_flags']
              and ast.literal_eval(assignments['ALLOWED'])=={'propext','Classical.choice','Quot.sound'})
        check('only Group657 can close and canonical seed is last genuine stock leaf',req['provenance']['groups_closed_if_gate_passes']==[657,716]
              and req['provenance']['root_problem_proved'] is False and req['native_seed_stock_stage']=='leaf26')
        lint_dir=GATE/'preflight/peer-quadrant-worktree-v1';lint=load(lint_dir/'audit.json')
        check('seven actual saved current lint passes, not Lean acceptance',lint['status']=='PASS_STATIC_LINT_ONLY'
              and lint['upstream_commit']==LINT_UPSTREAM and lint['trusted_inputs_unchanged'] is True
              and lint['lean_executed'] is False and lint['canonical_stock_acceptance_claimed'] is False and len(lint['stages'])==7)
        by_path={r['path']:r for r in trusted};check('thirteen actual lint inputs',len(lint['trusted_inputs'])==13)
        for row in lint['trusted_inputs']:
            check('actual lint input equals final immutable input: '+row['path'],pin(row)==pin(by_path[row['path']])==identity((lint_dir/row['path']).read_bytes()))
        for stage,result in zip(stages,lint['stages']):
            check('actual executed lint source and command: '+stage['id'],result['id']==stage['id'] and pin(result['source'])==pin(stage)
                  and result['source_path']==stage['source_path'] and result['argv']==['python3','-I','tools/lint.py',stage['path'],'data/catalog.json']
                  and result['exit_code']==0 and result['passed'] is True)
            verdict=result['verdict']
            check('actual exact lint contract: '+stage['id'],verdict['ok'] is True and verdict['errors']==[]
                  and all(verdict[k]==stage['expected'][k] for k in ('type','problem','theorem','imports','target'))
                  and len(verdict.get('hypotheses',[]))==stage['hypothesis_count'])
            for stream in ('stdout','stderr'):
                data=(lint_dir/result[stream]).read_bytes()
                check('actual raw lint stream digest: '+stage['id']+'/'+stream,identity(data)==result[stream+'_identity'])
                check('raw lint '+stream+' content: '+stage['id'],data==b'' if stream=='stderr' else json.loads(data)==verdict)
        binding=load(GATE/'preflight-binding.json');refresh=load(GATE/'executed-lint-upstream-refresh.json')
        check('immutable preflight binding claims no duplicate execution',binding['source_commit']==SOURCE and binding['upstream_commit']==UPSTREAM
              and binding['duplicate_lint_run_performed'] is False and binding['lean_executed'] is False and binding['canonical_stock_acceptance_claimed'] is False
              and binding['lint_report_identity']==identity((lint_dir/'audit.json').read_bytes()))
        check('direct actual-lint-to-final-upstream receipt agrees',refresh['actual_lint_upstream']==LINT_UPSTREAM and refresh['final_upstream']==UPSTREAM
              and refresh['all_109_git_blobs_identical'] is True and refresh['changed_pins']==[] and refresh['changed_tools_data_paths']==[]
              and refresh['duplicate_lint_execution'] is False and refresh['native_execution'] is False)
        old_flow=yaml.load(before['e107-packet-group256-8738.yml'],Loader=yaml.BaseLoader)
        workflow=yaml.load(raw['e107-packet-group657-df99.yml'],Loader=yaml.BaseLoader)
        def scope_map(value):
            if isinstance(value,dict):return {k:scope_map(v) for k,v in value.items()}
            if isinstance(value,list):return [scope_map(v) for v in value]
            if isinstance(value,str):return value.replace('Group256','Group657').replace('group256','group657').replace('8738','df99').replace(old['upstream']['commit'],UPSTREAM)
            return value
        expected_flow=scope_map(old_flow);gate_path='verification/e107-reduced-9538/session-df99/group657/gate'
        # The immutable four-leaf baseline lives in gate/rebound. This group's
        # reviewed handoff places the driver directly in its own gate directory.
        expected_flow['jobs']['canonical']['env']['DRIVER']=gate_path
        expected_flow['on']['push']['paths']=[gate_path+'/check.py',gate_path+'/request.json',req['workflow_path']]+[r['source_path'] for r in sources]
        expected_flow['jobs']['canonical']['steps'][1]['with']['sparse-checkout']='\n'.join([
            '/'+gate_path+'/', '/'+stages[0]['source_path'], '/'+stages[1]['source_path'],
            '/lemmas/E107SessionDf99/PacketGroups/Group657/', '/'+req['workflow_path'], ''])
        check('entire parsed workflow changes only scope paths and upstream pin',workflow==expected_flow)
        check('workflow retains read-only permission and original runner budget',workflow['permissions']=={'contents':'read'}
              and workflow['jobs']['canonical']['runs-on']=='ubuntu-24.04' and workflow['jobs']['canonical']['timeout-minutes']=='335')
        steps=workflow['jobs']['canonical']['steps']
        check('all checkout and artifact actions pinned unchanged',[s['uses'] for s in steps if 'uses' in s]
              == ['actions/checkout@11d5960a326750d5838078e36cf38b85af677262']*3+['actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02'])
        check('all checkouts disable persisted credentials',all(s['with']['persist-credentials']=='false' for s in steps if s.get('uses','').startswith('actions/checkout@')))
        check('failure and success evidence always uploaded',steps[-1]['if']=='always()' and steps[-1]['with']['if-no-files-found']=='error'
              and steps[-1]['with']['retention-days']=='30' and '${{ runner.temp }}/result/' in steps[-1]['with']['path'])
        inventory=load(GATE/'FINAL_FILE_INVENTORY.json')
        check('final payload binds actual source and no execution claim',inventory['source_commit']==SOURCE
              and inventory['workflow_activated'] is False and inventory['group657_proved'] is False)
        for row in inventory['files']:
            check('frozen complete gate payload: '+row['path'],identity((GATE/row['path']).read_bytes())==pin(row))
        report['payload_file_count']=len(inventory['files'])
        for name,data in raw.items():check('final file remained frozen during review: '+name,data==(GATE/name).read_bytes())
        report['status']='INDEPENDENT_FINAL_GATE_REVIEW_PASS_CANONICAL_EXECUTION_PENDING'
        return 0
    except Exception as exc:
        report['status']='REVIEW_FAILED';report['exception']=repr(exc);return 1
    finally:
        report['passed_checks']=sum(r['passed'] for r in checks);report['failed_checks']=sum(not r['passed'] for r in checks)
        report['finished_utc']=dt.datetime.now(dt.timezone.utc).isoformat();report['review_script']=identity(Path(__file__).read_bytes())
        (OUT/'report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
        print(json.dumps({k:report[k] for k in ('status','passed_checks','failed_checks')},indent=2))

if __name__=='__main__':
    raise SystemExit(main())
