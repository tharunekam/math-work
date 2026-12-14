#!/usr/bin/env python3
"""Independent static review of the owned rows; never invokes Lean."""
from pathlib import Path
import ast, copy, datetime, hashlib, json, re, subprocess
import yaml

ROOT = Path('/workspace/scratch/67c9953d4cb1/e1052')
GIT = Path('/workspace/scratch/67c9953d4cb1/pr221058-registry-3beb')
PREFIX = Path('verification/erdos1052/session-3beb/rows737-739-740')
OLD = Path('verification/erdos1052/session-3beb/rows710-712')
SOURCE = 'df37b2cf4d255edbd20ee3d17c3d5435f4847b7a'
CLAIM = '324f646d32f5d9dfe3d9f27de49d01371ef1cf60'
CHECKER_SHA = 'ab3610371a6e1c52489a29736e4737e822d784f6e8a08b5548cc5002e7eeea1f'
AUDIT_SHA = '9a60372a599313b863e88bba44a06f62c6a6b009e03be574c712c88bee30e562'
WORKFLOW_SHA = 'a84268b774d1965cf526816510306260bc15dd466a3a42fc646f06d5ea161e27'
MANIFEST_SHA = '243db9d6cefcb057c17ede3a8e6949fcfe7e15fabf1e00bcd644b920e5be1dfd'
PINNED = {
 737: (10597,274,'a7a45f41bf09e4de6bfd69a107f94bfe2fb50a90ce8d48f138f24fc8ce98f84c','117d51960f3032d62fde90884f4efa0715c824fe'),
 739: (23893,807,'e3027c6ca97cf381423dc96efe28c387b6d74f4d3f06926b6f314412faf81f8a','4996900761081831c64079d87c8583fabe74e5a7'),
 740: (6637,130,'fd5fd13e281034e4a405b2912bb705d094286ca06a904021feb20dc915c56b7b','76c74862a0e7dcb05c416ff29f678c22f3440406'),
}
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def text(p): return Path(p).read_bytes().decode('utf-8')
def norm(s): return re.sub(r'\s+','',s)
def signature(s,n):
    v=re.findall(r'\btheorem\s+'+n+r'\s*:\s*(.*?)\s*:=',s,re.S)
    assert len(v)==1,(n,len(v))
    return norm(v[0])
def imports(s): return re.findall(r'^import\s+([\w.]+)\s*$',s,re.M)
def scalar_assignments(tree):
    return {n.targets[0].id:n for n in tree.body
            if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def parse_cursor(s):
    tokens=re.findall(r'\s+|\d+|some|none|[\[\](),⟨⟩]',s)
    assert ''.join(tokens)==s
    v=ast.literal_eval(re.sub(r'\bsome\s+','',s).replace('none','None').replace('⟨','(').replace('⟩',')'))
    assert isinstance(v,tuple) and len(v)==2 and isinstance(v[0],list) and type(v[1]) is int and v[1]>=0
    for depth,state in v[0]:
        assert type(depth) is int and depth>=0
        if state is not None:
            lower,tags,ratio=state
            assert type(lower) is int and lower>=0 and isinstance(tags,list)
            assert all(type(t) is int and t>=0 for t in tags)
            assert isinstance(ratio,tuple) and len(ratio)==2
            assert all(type(t) is int and t>=0 for t in ratio)
    return v
def expanded(cell):
    value=cell>>7; digit=1; code=0; count=0
    while value:
        if value&1: d=8;value>>=1
        else: d=1 if value&2 else 0;value>>=2
        code+=digit*d;digit*=9;count+=1
    return code,count

def main():
    checker=ROOT/PREFIX/'checker/run_checks.py'
    baseline=ROOT/OLD/'checker/run_checks.py'
    assert sha(checker.read_bytes())==CHECKER_SHA
    assert sha(baseline.read_bytes())=='f996f6d3e0caf18bbcc06fc3c700d6814a6ed3e4c12a7df98967b62727ef9179'
    current_ast,old_ast=ast.parse(text(checker)),ast.parse(text(baseline))
    cur,old=scalar_assignments(current_ast),scalar_assignments(old_ast)
    assert ast.literal_eval(cur['ROWS'].value)==PINNED
    assert ast.literal_eval(cur['PREFIX'].value.args[0])==str(PREFIX)
    normalized=copy.deepcopy(current_ast)
    for node in normalized.body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ('PREFIX','ROWS'):
            node.value=copy.deepcopy(old[node.targets[0].id].value)
    assert ast.dump(normalized,include_attributes=False)==ast.dump(old_ast,include_attributes=False)
    functions=[n.name for n in current_ast.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]
    functions += [c.name+'.'+n.name for c in current_ast.body if isinstance(c,ast.ClassDef)
                  for n in c.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]
    assert len(functions)==24

    selection=json.loads((ROOT/PREFIX/'row-selection.json').read_bytes())
    assert [r['index'] for r in selection['rows']]==list(PINNED)
    audit_raw=(ROOT/PREFIX/'foundation/construction-audit.json').read_bytes()
    assert sha(audit_raw)==AUDIT_SHA
    audit=json.loads(audit_raw)
    assert audit['source_ref_claim_commit']==CLAIM
    assert {r['packet'] for r in audit['rows']}==set(PINNED)
    combined_raw=(ROOT/PREFIX/'generated-files-manifest.json').read_bytes()
    assert sha(combined_raw)==MANIFEST_SHA
    combined=json.loads(combined_raw)
    assert combined['claim_commit']==CLAIM and combined['file_count']==len(combined['files'])==161
    old_audit=json.loads((ROOT/OLD/'foundation/construction-audit.json').read_bytes())
    assert sha((ROOT/OLD/'foundation/construction-audit.json').read_bytes())=='b6049abdcb7111c17135b78e9f1326ef6174b889fcbb4caa0200f7e56ecc3179'
    old_row=next(r for r in old_audit['rows'] if r['packet']==710)
    old_expected={x['path']:x for x in old_row['generated_files']}
    for n in ('Data','Initial','Segment000','Assembly'):
        p=f'lemmas/E1052Session3beb/Row710/{n}.lean'
        assert sha((ROOT/p).read_bytes())==old_expected[p]['sha256']
    old_guard=ROOT/old_row['explicit_guard']['path']
    assert sha(old_guard.read_bytes())==old_row['explicit_guard']['sha256']
    old_certificate=re.search(r'def cell : Nat := (0x[0-9a-f]+)',text(ROOT/'lemmas/E1052Session3beb/Row710/Data.lean')).group(1)
    graph_paths=[str(PREFIX)]+[f'lemmas/E1052Session3beb/Row{x}' for x in PINNED]+[
      'lemmas/H3ResidualF2f3/Composition.lean','lemmas/H3SegmentedF2f3/Adapter.lean','lemmas/E1052H3Ced9/remaining']
    tree_data=subprocess.check_output(['git','ls-tree','-r','-z',SOURCE,'--',*graph_paths],cwd=GIT)
    tree={}
    for entry in tree_data.split(b'\0'):
        if entry:
            header,path=entry.split(b'\t',1);mode,kind,oid=header.decode().split()
            tree[path.decode()]=(mode,kind,oid)
    bound={}
    def bind(path,expected_sha=None,expected_bytes=None,expected_blob=None):
        p=ROOT/path
        if not p.is_file():
            p=ROOT/PREFIX/'originals'/Path(path).name
        if not p.is_file() and Path(path).name=='PureNumericDefault.lean':
            p=ROOT.parent/'e1052-runtime/PureNumericDefault.lean'
        raw=p.read_bytes();identity={'bytes':len(raw),'sha256':sha(raw),'git_blob_sha1':blob(raw)}
        if expected_sha is not None:assert identity['sha256']==expected_sha,path
        if expected_bytes is not None:assert identity['bytes']==expected_bytes,path
        if expected_blob is not None:assert identity['git_blob_sha1']==expected_blob,path
        assert tree[path]==('100644','blob',identity['git_blob_sha1']),path
        bound[path]={**identity,'immutable_source_commit':SOURCE}
        return raw.decode()
    bind(str(PREFIX/'foundation/construction-audit.json'),AUDIT_SHA)
    bind(str(PREFIX/'generated-files-manifest.json'),MANIFEST_SHA)
    for f in combined['files']:
        bind(f['path'],f['sha256'],f['bytes'],f['git_blob_sha1'])
    assert sum(f['bytes'] for f in combined['files'])==combined['bytes']
    foundation={}
    for f in audit['foundation_sources']:
        value=bind(f['path'],f['sha256'],f['bytes'])
        module='PureNumericDefault' if Path(f['path']).name=='PureNumericDefault.lean' else f['path'][:-5].replace('/','.')
        foundation[module]=(f['path'],value)
    assert set(foundation)=={'PureNumericDefault','lemmas.H3ResidualF2f3.Composition','lemmas.H3SegmentedF2f3.Adapter'}
    for name in ('Generate.lean','build_row.py'):
        assert (ROOT/PREFIX/'tooling'/name).read_bytes()==(ROOT/OLD/'tooling'/name).read_bytes()

    results=[]
    for packet,(base,index,source_sha,source_blob) in PINNED.items():
        row=next(r for r in audit['rows'] if r['packet']==packet)
        selected=next(r for r in selection['rows'] if r['index']==packet)
        assert selected['row']['base']==base and selected['row']['original_index']==index
        assert row['base']==base and row['original_index']==index and row['mode']=='ordinary'
        assert row['segments']==31 and row['cursor_count']==32 and row['source_file_count']==35
        original=bind(row['original_source']['path'],source_sha,selected['source_binding']['bytes'],source_blob)
        assert row['original_source']['commit']=='61fa3e91347285df3e135ed9ecc204f34b9a0f56'
        assert row['original_source']['blob_sha1']==source_blob
        certificate=selected['row']['certificate'];cell=int(certificate,16)
        assert re.findall(r'0x[0-9a-f]+',original)==[certificate,certificate]
        assert f'namespace E1052H3Ced9.Remaining.Ordinary{base}' in original
        wanted_names={'Data.lean','Initial.lean','Assembly.lean'}|{f'Segment{i:03}.lean' for i in range(31)}
        module_root=ROOT/f'lemmas/E1052Session3beb/Row{packet}'
        assert {p.name for p in module_root.glob('*.lean')}==wanted_names
        row_sources={}
        for item in row['generated_files']:
            s=bind(item['path'],item['sha256'],item['bytes'])
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|elab|macro|run_tac)\b',s),item['path']
            if item['path'].startswith('lemmas/'):
                row_sources[item['path'][:-5].replace('/','.')]=(item['path'],s)
        assert len(row_sources)==34
        data=text(module_root/'Data.lean');assembly=text(module_root/'Assembly.lean')
        assert f'def cell : Nat := {certificate}\n' in data
        assert 'def cut : Nat := 2 ^ (cell % 128)\n' in data
        cursor_matches=re.findall(r'^def cursor(\d{3}) : Cursor := ([^\n]+)$',data,re.M)
        assert [int(i) for i,_ in cursor_matches]==list(range(32))
        trace_path=ROOT/PREFIX/f'row{packet}/logs/generate-32-v1.stdout.log'
        trace=trace_path.read_bytes().decode()
        trace_matches=re.findall(r'^CURSOR\t(\d+)\t([^\n]+)$',trace,re.M)
        assert [(int(i),s) for i,s in cursor_matches]==[(int(i),s) for i,s in trace_matches]
        assert trace.splitlines()[-1]=='DONE\t31' and len(trace.splitlines())==33
        cursors=[parse_cursor(s) for _,s in cursor_matches]
        code,encoded_actions=expanded(cell)
        assert cursors[0]==([(55,(2048,[31,223,607],(1,1)))],code)
        assert cursors[-1]==([],0)
        assert all(x[0] for x in cursors[:-1])
        assert all(cursors[i+1][1]==cursors[i][1]//(9**32) for i in range(31))
        zero_indices=[i for i,x in enumerate(cursors) if x[1]==0]
        assert zero_indices==[31]
        for _,cursor in enumerate(cursors):
            value=cursor[1]
            while value:
                assert value%9 in (0,1,8)
                value//=9
        def replace_row(s):
            s=s.replace(old_certificate,certificate).replace('Row710',f'Row{packet}').replace('row710',f'row{packet}')
            s=s.replace('Ordinary12589',f'Ordinary{base}')
            s=re.sub(r'\b12589\b',str(base),s)
            return s.replace('[354]',f'[{index}]')
        old_data=text(ROOT/'lemmas/E1052Session3beb/Row710/Data.lean')
        strip_cursors=lambda s:re.sub(r'^def cursor\d{3} : Cursor := [^\n]+\n','',s,flags=re.M)
        assert norm(strip_cursors(data))==norm(strip_cursors(replace_row(old_data)))
        assert text(module_root/'Initial.lean')==replace_row(text(ROOT/'lemmas/E1052Session3beb/Row710/Initial.lean'))
        segment_base=replace_row(text(ROOT/'lemmas/E1052Session3beb/Row710/Segment000.lean'))
        for i in range(31):
            mapping={'segment000':f'segment{i:03}','residual000':f'residual{i:03}','cursor000':f'cursor{i:03}','cursor001':f'cursor{i+1:03}'}
            expected=re.sub(r'\b(?:segment000|residual000|cursor000|cursor001)\b',lambda m:mapping[m.group(0)],segment_base)
            assert text(module_root/f'Segment{i:03}.lean')==expected,(packet,i)
        expected_assembly=replace_row(text(ROOT/'lemmas/E1052Session3beb/Row710/Assembly.lean'))
        first_block='\n'.join([f'import lemmas.E1052Session3beb.Row{packet}.Initial']+[f'import lemmas.E1052Session3beb.Row{packet}.Segment{i:03}' for i in range(31)])
        expected_assembly=re.sub(r'\A(?:import [^\n]+\n)+',first_block+'\n',expected_assembly)
        # Renderer uses one grouping pair for every trans argument.
        expr='(show denote cursor031 = some 0 from rfl)'
        for i in range(30,-1,-1):expr=f'residual{i:03}.trans ({expr})'
        expected_assembly=re.sub(r'(theorem complete : denote cursor000 = some 0 :=\n  )[^\n]+',lambda m:m.group(1)+expr,expected_assembly)
        assert assembly==expected_assembly,('assembly template',packet)
        for name in ('position','accepted','closed'):assert signature(original,name)==signature(assembly,name)
        guard=bind(row['explicit_guard']['path'],row['explicit_guard']['sha256'],row['explicit_guard']['bytes'])
        assert guard==replace_row(text(old_guard)),('explicit guard',packet)
        assert 'set_option autoImplicit false' in guard and 'set_option relaxedAutoImplicit false' in guard
        assert re.findall(r'^#print axioms (.+)$',guard,re.M)==[f'_root_.E1052H3Ced9.Remaining.Ordinary{base}.{n}' for n in ('position','accepted','closed')]
        graph={n:imports(s) for n,(_,s) in {**foundation,**row_sources}.items()}
        seen,active,order=set(),set(),[]
        def visit(n):
            assert n not in active
            if n in seen:return
            active.add(n)
            for dep in graph[n]:
                if dep in graph:visit(dep)
                else:assert n=='PureNumericDefault' and (dep=='Init' or dep.startswith('Init.')),(n,dep)
            active.remove(n);seen.add(n);order.append(n)
        visit(f'lemmas.E1052Session3beb.Row{packet}.Assembly')
        assert seen==set(graph) and len(seen)==37 and order[0]=='PureNumericDefault'
        assert imports(guard)==[f'lemmas.E1052Session3beb.Row{packet}.Assembly']
        assert len(graph['PureNumericDefault'])==32 and 'Init' in graph['PureNumericDefault']
        results.append({'packet':packet,'base':base,'original_index':index,'certificate_sha256':sha(certificate.encode()),
          'cut_exponent':cell%128,'segments':31,'full_cursors':32,'encoded_actions_diagnostic_only':encoded_actions,
          'zero_code_cursor_indices':zero_indices,'terminal':{'pending':[],'code':0},
          'ordered_pending_items_checked':sum(len(v[0]) for v in cursors),
          'all_state_fields_preserved':True,'initial_expansion_matches_original_base9_decoder':True,
          'all_32_action_code_suffixes_match':True,'exact_accepted_module_templates':True,
          'all_three_original_signatures_equal':True,'root_qualified_guard_exact':True,
          'closed_project_modules':37,'sealed_modules_including_guard':38,
          'expected_strict_compiles':38,'expected_kernel_replays':38,'expected_commands':77,'expected_bound_inputs':40,
          'boundary':'No claim that encoded instruction count equals actual final actions; any implicit zero-code tail is inside the final full32-action segment. Genuine Lean segment acceptance remains required.'})

    workflow_raw=(ROOT/PREFIX/'checker/workflow.prepared.yml').read_bytes()
    assert sha(workflow_raw)==WORKFLOW_SHA
    old_workflow=(ROOT/OLD/'checker/workflow.prepared.yml').read_bytes()
    assert sha(old_workflow)=='8e5ec29c67f41a7bb61555bb934fb4f825ebe425c85815bdb816c9549acce4c2'
    expected=old_workflow.decode().replace('rows710-712','rows737-739-740').replace('rows710/712','rows737/739/740').replace('[710, 712]','[737, 739, 740]')
    expected=expected.replace('            /lemmas/E1052Session3beb/Row710/\n            /lemmas/E1052Session3beb/Row712/','            /lemmas/E1052Session3beb/Row737/\n            /lemmas/E1052Session3beb/Row739/\n            /lemmas/E1052Session3beb/Row740/')
    expected=expected.replace('            /lemmas/E1052H3Ced9/remaining/CellOrdinary12589.lean\n            /lemmas/E1052H3Ced9/remaining/CellOrdinary4001.lean','            /lemmas/E1052H3Ced9/remaining/CellOrdinary10597.lean\n            /lemmas/E1052H3Ced9/remaining/CellOrdinary23893.lean\n            /lemmas/E1052H3Ced9/remaining/CellOrdinary6637.lean')
    assert workflow_raw==expected.encode(),'workflow undeclared difference'
    workflow=yaml.load(workflow_raw,Loader=yaml.BaseLoader)
    assert workflow['on']['push']=={'branches':['swarm/problem-Erdos1052.erdos_1052'],'paths':['.github/workflows/e1052-rows737-739-740-3beb.yml',str(PREFIX/'checker/request.json')]}
    assert workflow['permissions']=={'contents':'read'}
    job=workflow['jobs']['verify']
    assert job['runs-on']=='ubuntu-24.04' and job['timeout-minutes']=='60'
    assert job['strategy']=={'fail-fast':'false','matrix':{'row':['737','739','740']}}
    assert workflow['concurrency']['cancel-in-progress']=='false'
    steps=job['steps'];source_checkout=steps[2]
    expression=lambda s:'$'+'{{ '+s+' }}'
    assert steps[0]['with']['ref']==expression('github.sha')
    assert source_checkout['with']['ref']==expression('steps.pins.outputs.source_commit')
    sparse=[s.strip().lstrip('/') for s in source_checkout['with']['sparse-checkout'].splitlines()]
    def covered(path):return any(path==p or path.startswith(p.rstrip('/')+'/') for p in sparse)
    proof_inputs=[p for p in bound if p.endswith('.lean') or p==str(PREFIX/'foundation/construction-audit.json')]
    assert all(covered(p) for p in proof_inputs)
    invocation=next(s['run'] for s in steps if s['name']=='Rebuild and independently check the complete exact row')
    assert '--source-checkout source' in invocation
    assert "--source-commit '"+expression('steps.pins.outputs.source_commit')+"'" in invocation
    assert "--audit-sha256 '"+expression('steps.pins.outputs.audit_sha256')+"'" in invocation
    assert "--row '"+expression('matrix.row')+"'" in invocation
    assert '--output results --emit-text-evidence' in invocation
    assert steps[-1]['if']=='always()' and steps[-1]['with']['retention-days']=='90'
    request_raw=(ROOT/PREFIX/'checker/request.json').read_bytes()
    request_sha=sha(request_raw)
    assert request_sha=='880f59b77427eca9131d3ece24feb45c181756d1483cab773e6a0fb81f540e79'
    request=json.loads(request_raw)
    assert request['state']=='READY_FOR_NATIVE_CHECK' and request['session_id']=='sess-20261214-0600-3beb'
    assert request['source_commit']==SOURCE and request['rows']==list(PINNED)
    assert request['construction_audit_sha256']==AUDIT_SHA and request['verifier_sha256']==CHECKER_SHA
    assert request['limits']=={'seconds':300,'rss_mib':3500,'threads':1}
    assert request['allowed_axioms']==['propext','Classical.choice','Quot.sound']
    assert request['lean_version']=='4.33.1'
    for key in ('lean_archive_sha256','lean_binary_sha256','leanchecker_binary_sha256'):
        assert request[key] in text(checker) and request[key] in workflow_raw.decode(),key
    assert request['lean_commit'] in text(checker)
    assert request['expected_counts']=={str(r):{'segments':31,'compiles':38,'replays':38,'commands':77} for r in PINNED}
    assert request['proofs_verified'] is False and request['root_proved'] is False and request['whole_H3_proved'] is False
    assert request['stock_verdict'] is None
    for path,entry in bound.items():
        p=ROOT/path
        if not p.is_file():p=ROOT/PREFIX/'originals'/Path(path).name
        if not p.is_file() and Path(path).name=='PureNumericDefault.lean':p=ROOT.parent/'e1052-runtime/PureNumericDefault.lean'
        assert sha(p.read_bytes())==entry['sha256'],('changed during review',path)
    assert sha(checker.read_bytes())==CHECKER_SHA and sha((ROOT/PREFIX/'foundation/construction-audit.json').read_bytes())==AUDIT_SHA
    report={'schema_version':1,'session_id':'sess-20261214-0600-3beb','reviewer':'/root/audit_prs',
      'reviewed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'STATIC_REVIEW_AND_IMMUTABLE_SOURCE_BINDING_PASSED_NATIVE_GATES_REQUIRED',
      'source_commit':SOURCE,'claim_commit':CLAIM,'checker_sha256':CHECKER_SHA,'audit_sha256':AUDIT_SHA,
      'workflow_sha256':WORKFLOW_SHA,'generated_manifest_sha256':MANIFEST_SHA,
      'final_request_sha256':request_sha,'final_request_local_pin_review_passed':True,
      'checker_complete_ast_equal_after_only_PREFIX_ROWS':True,'unchanged_function_count':len(functions),
      'workflow_equal_after_only_row_and_path_substitutions':True,'workflow_source_and_audit_request_routing_verified':True,
      'workflow_sparse_source_closure_complete':True,'all_generated_manifest_entries_verified':161,
      'immutable_bound_files':len(bound),'bound_files':bound,'rows':results,
      'proof_compiler_commands_executed':0,'native_kernel_commands_executed':0,'shared_mutations':False,
      'request_boundary':'The exact local READY request is authenticated at the recorded raw SHA. Activation-commit readback remains the separate parent check.',
      'script_sha256':sha(Path(__file__).read_bytes())}
    out=ROOT/PREFIX/'checker/independent-source-workflow-review.json'
    out.write_bytes((json.dumps(report,indent=2,sort_keys=True)+'\n').encode())
    print(json.dumps({k:v for k,v in report.items() if k!='bound_files'},indent=2))
if __name__=='__main__':main()

