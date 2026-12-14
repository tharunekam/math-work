#!/usr/bin/env python3
"""Authenticate actual hosted artifacts and receipts; do not run Lean or alter refs."""
import hashlib
import json
import re
import tarfile
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
ARCHIVES = HERE.parent / 'glue-result-49236918837'
RESULT = ARCHIVES / 'result'
DEPS = ARCHIVES / 'dependencies'
RUN = 49236918837
JOB = 151473903035
HEAD = '2f3c761e3363f4c250a3ab0d571fb0f9961015aa'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
EXPECTED_ARCHIVES = {
    'result': (17897307,'20541407c54352e13f96f2504f95ae5994f39e73138b71d87536cf237e4a4b6c',16728141552),
    'dependencies': (439747,'bf399e7841ae9032de9cc5a9a1214e58e2938aeaa63f3494831562b67a0d7ef9',16728126388),
}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def binding(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def verify(data, record, label):
    actual = binding(data)
    for field in ['bytes','sha256','git_blob']:
        if field in record:
            need(actual[field] == record[field], label + ': ' + field)
    return actual


def read_json(path):
    return json.loads(path.read_text())


def safe_name(name):
    p = PurePosixPath(name)
    need(not p.is_absolute() and '..' not in p.parts and str(p) == name and name != '.', 'safe relative path')


def main():
    api = read_json(HERE/'api-run.json')
    need(api['id'] == RUN and api['head_sha'] == HEAD and api['run_attempt'] == 1, 'actual run identity')
    need(api['event'] == 'push' and api['head_branch'] == 'swarm/problem-Erdos1052.erdos_1052', 'event identity')
    need(api['conclusion'] == 'success' and api['status'] == 'completed', 'actual workflow success')
    jobs = read_json(HERE/'api-jobs.json')['jobs']
    need(len(jobs) == 1 and jobs[0]['id'] == JOB and jobs[0]['conclusion'] == 'success', 'actual job')
    artifact_api = {a['id']:a for a in read_json(HERE/'api-artifacts.json')['artifacts']}
    archive_records = []
    member_records = []
    for group,(size,digest,artifact_id) in EXPECTED_ARCHIVES.items():
        data = (ARCHIVES/(group+'.zip')).read_bytes()
        verify(data, {'bytes':size,'sha256':digest}, 'downloaded '+group+' ZIP')
        a = artifact_api[artifact_id]
        need(a['size_in_bytes'] == size and a['digest'] == 'sha256:'+digest, 'API artifact digest')
        need(a['workflow_run']['id'] == RUN and a['workflow_run']['head_sha'] == HEAD, 'artifact event')
        seen=set()
        with zipfile.ZipFile(ARCHIVES/(group+'.zip')) as z:
            for item in z.infolist():
                if item.is_dir():
                    continue
                safe_name(item.filename)
                need(item.filename not in seen, 'duplicate ZIP member')
                seen.add(item.filename)
                path=ARCHIVES/group/item.filename
                need(path.is_file() and not path.is_symlink(), 'ordinary extracted member')
                actual=z.read(item)
                need(actual == path.read_bytes(), 'byte-identical extracted member '+item.filename)
                member_records.append({'artifact':group,'path':item.filename,**binding(actual)})
        need(seen == {str(x.relative_to(ARCHIVES/group)) for x in (ARCHIVES/group).rglob('*') if x.is_file()}, 'no unindexed extracted files')
        archive_records.append({'artifact':group,'artifact_id':artifact_id,'member_count':len(seen),**binding(data)})

    transport=read_json(HERE/'text-evidence.json')
    need(transport['github_sha'] == HEAD and transport['github_run_id'] == str(RUN) and
         transport['github_run_attempt'] == '1' and transport['stage'] == 'check', 'text event binding')
    need(set(transport['files']) == set(transport['index']) and len(transport['files']) == 39, '39 indexed texts')
    for name,text in transport['files'].items():
        safe_name(name)
        verify(text.encode(),transport['index'][name],'transport '+name)
        need(text.encode() == (RESULT/name).read_bytes(),'transport matches actual artifact '+name)
    log=(HERE/'job.log').read_text()
    marker='H3_GLUE_EVIDENCE_JSON='
    lines=[line.split(marker,1)[1] for line in log.splitlines() if marker in line]
    need(len(lines)==1 and json.loads(lines[0]) == transport,'decoded actual log marker')
    need('H3_GLUE_DEPENDENCY_EVIDENCE_JSON=' not in log,'no emitted dependency marker')

    manifest=read_json(RESULT/'manifest.json')
    source=read_json(RESULT/'source-binding.json')
    accepted=read_json(RESULT/'conditional-glue.json')
    need(source['harness_commit'] == HEAD and source['github_run_id'] == str(RUN), 'source event')
    verify((RESULT/'check.py').read_bytes(),{'sha256':source['driver_sha256'],'git_blob':'2c57bc3bfef0df2a385d23ef16d079e7c62974be'},'actual driver')
    verify((RESULT/'manifest.json').read_bytes(),{'sha256':source['manifest_sha256'],'git_blob':'24fecc5688f7f98e46142b0fa3fdfaa703116ed4'},'actual manifest')
    verify((RESULT/'workflow.yml').read_bytes(),{'sha256':source['workflow_sha256']},'actual workflow')
    verify((RESULT/'inherited-H3Prefix0366.lean').read_bytes(),
           {'bytes':497795,'sha256':manifest['prefix_sha256'],'git_blob':manifest['prefix_git_blob']},'original prefix')
    need(accepted['status']=='CONDITIONAL_GLUE_VERIFIED' and accepted['original_mode_row_obligations']==922,
         'exact conditional result')
    need(accepted['concrete_row_closures_supplied']==0 and accepted['full_H3_proof'] is False and
         accepted['stock_verdict'] is None and accepted['all_row_premises_remain_explicit'],'conditional scope')
    for field,name in {'source_binding_sha256':'source-binding.json','dependency_pins_sha256':'dependency-pins.json',
                       'native_imports_sha256':'native-imports.json','commands_sha256_at_acceptance':'commands.json',
                       'memory_policy_sha256':'memory-policy.json'}.items():
        verify((RESULT/name).read_bytes(),{'sha256':accepted[field]},'acceptance chain '+name)
    for name,meta in manifest['sources'].items():
        verify((RESULT/'modules'/name).read_bytes(),meta,'actual checked source '+name)
    for obj in accepted['objects']:
        verify((RESULT/'modules'/Path(obj['path']).name).read_bytes(),obj,'actual checked native object')
    need(len(accepted['objects'])==5,'all five checked native objects')

    canonical_pins={r['path']:r['git_blob'] for r in manifest['upstream_inputs']}
    canonical_verified=[]
    for row in source['canonical_inputs']:
        need(canonical_pins[row['repository_path']]==row['git_blob'],'canonical Git pin')
        if row['repository_path']=='data/catalog.json':
            continue
        filename=Path(row['repository_path']).name
        if row['repository_path'].startswith('reductions/'):
            filename='R_'+filename.removesuffix('.lean').replace('.','_')+'.lean'
        verify((RESULT/'canonical-sources'/filename).read_bytes(),row,'canonical source '+filename)
        canonical_verified.append(row['repository_path'])
    need(len(canonical_verified)==15,'nine canonical reductions and six checker sources')
    staged=read_json(RESULT/'staged-canonical-sources.json')
    need(len(staged)==9,'nine staged canonical modules')
    for row in staged:
        verify((RESULT/'canonical-sources'/Path(row['path']).name).read_bytes(),row,'staged source')
    native=read_json(RESULT/'native-imports.json')
    native_pins={r['path'].split('/formal/',1)[1]:r for r in native}
    native_seen=set()
    with tarfile.open(RESULT/'native-imports.tar.gz','r:gz') as tar:
        for member in tar.getmembers():
            need(member.isfile(),'native archive regular file')
            safe_name(member.name)
            need(member.name in native_pins and member.name not in native_seen,'exact native archive member')
            native_seen.add(member.name)
            verify(tar.extractfile(member).read(),native_pins[member.name],'canonical native object '+member.name)
    need(native_seen==set(native_pins) and len(native_seen)==24,'all 24 canonical native entries')

    commands=read_json(RESULT/'commands.json')
    final_commands=read_json(DEPS/'commands.json')
    need(len(commands)==16 and len(final_commands)==17 and final_commands[:-1]==commands,'full immutable command prefix')
    need(final_commands[-1]['name']=='constant-dependencies','one additional optional command')
    require_names=['download-compiler','extract-compiler','lean-version','mathlib-cache','canonical-build','canonical-no-build']
    require_names += [kind+'-'+m for m in manifest['compile_order'] for kind in ['compile','kernel']]
    require_names += ['constant-dependencies']
    need([c['name'] for c in final_commands]==require_names,'exact actual command order')
    resource_records=[]
    for command in final_commands:
        directory=DEPS if command['name']=='constant-dependencies' else RESULT
        need(command['exit_code']==0,'actual zero exit '+command['name'])
        wrapped=command['executed_argv']
        need(wrapped[:3]==['/usr/bin/time','-v','-o'] and wrapped[4:6]==['timeout','--kill-after=30s']
             and wrapped[7:]==command['argv'],'actual process timeout wrapper')
        need(command['elapsed_seconds']<int(wrapped[6].removesuffix('s'))+30,'actual deadline')
        for field in ['stdout','stderr','resources']:
            record=command[field]
            path=directory/Path(record['path']).name
            verify(path.read_bytes(),record,'raw actual '+command['name']+'.'+field)
        stats=(directory/Path(command['resources']['path']).name).read_text()
        need(re.search(r'\tExit status: 0\s*$',stats) is not None,'resource zero exit')
        rss=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',stats)[1])
        resource_records.append({'name':command['name'],'maximum_resident_kib':rss,
                                 'elapsed_seconds':command['elapsed_seconds'],'deadline_seconds':int(wrapped[6][:-1])})
        if command['name'].startswith('compile-'):
            module=command['name'].removeprefix('compile-')
            flags=['lean','-j1','-DElab.async=false','-DwarningAsError=true']
            if module in ['PureNumericDefault','IndexedRowsB3e8','SemanticRowsTypeGuardB3e8']:
                flags+=['-M3500']
            flags+=['--json','-o',str(Path(command['cwd'])/(module+'.olean')),str(Path(command['cwd'])/(module+'.lean'))]
            need(command['argv']==flags,'unchanged strict actual compiler flags')
            need((directory/Path(command['stderr']['path']).name).read_bytes()==b'','clean compiler stderr')
        if command['name'].startswith('kernel-'):
            module=command['name'].removeprefix('kernel-')
            need(command['argv']==['leanchecker','-v',module],'actual independent replay argv')
            need((directory/Path(command['stdout']['path']).name).read_text()=='replaying '+module+'\n','exact kernel marker')
            need((directory/Path(command['stderr']['path']).name).read_bytes()==b'','clean checker stderr')
    need('4.33.1' in (RESULT/'lean-version.stdout').read_text() and
         '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in (RESULT/'lean-version.stdout').read_text(),'actual Lean version')
    need(read_json(RESULT/'compiler-archive.json')['sha256']==manifest['lean_archive_sha256'],'official compiler archive pin')
    executables=read_json(RESULT/'executables.json')
    need(executables['lean']['sha256']=='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550' and
         executables['leanchecker']['sha256']=='84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0','actual executable receipts')

    audits=[]
    for module in manifest['compile_order']:
        messages=[json.loads(x) for x in (RESULT/('compile-'+module+'.stdout')).read_text().splitlines() if x.strip()]
        wanted=[(i,line.removeprefix('#print axioms ')) for i,line in enumerate((RESULT/'modules'/(module+'.lean')).read_text().splitlines(),1)
                if line.startswith('#print axioms ')]
        need(len(messages)==len(wanted),'no unrequested compiler information')
        for line_number,name in wanted:
            found=[m for m in messages if m['severity']=='information' and m['pos']=={'line':line_number,'column':0}
                   and Path(m['fileName']).name==module+'.lean' and m['data'].startswith("'"+name+"' ")]
            need(len(found)==1,'exact named source-position axiom report')
            report=' '.join(found[0]['data'].split())
            if report=="'"+name+"' does not depend on any axioms":
                axioms=[]
            else:
                match=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",report)
                need(match is not None,'well-formed axiom report')
                axioms=sorted(x.strip() for x in match[1].split(',') if x.strip())
            need(set(axioms)<=ALLOWED,'approved axiom set')
            audits.append({'name':name,'source_line':line_number,'report':report,'axioms':axioms})
    need(len(audits)==14 and audits==accepted['axiom_audits'],'all fourteen reparsed audits')

    graph=read_json(DEPS/'constant-dependencies.json')
    projection=read_json(DEPS/'constant-dependencies.relevant.json')
    graph_receipt=read_json(DEPS/'dependency-tooling-receipt.json')
    verify((DEPS/'constant-dependencies.json').read_bytes(),graph_receipt['output'],'full actual dependency graph')
    verify((DEPS/'DependencyAuditB3e8.lean').read_bytes(),graph_receipt['source'],'actual dependency tool source')
    need((DEPS/'DependencyAuditB3e8.lean').read_bytes()==(RESULT/'DependencyAuditB3e8.lean').read_bytes(),'same dependency tool bytes')
    need(graph['missing_constants']==[] and all(r['missing_constants']==[] for r in graph['roots']),'complete graph names')
    expected_projection={'scope':'Relevant constants and direct edges projected from the full retained graph',
        'full_graph_sha256':binding((DEPS/'constant-dependencies.json').read_bytes())['sha256'],
        'roots':[{'root':r['root'],'relevant_constants':r['relevant_constants'],'missing_constants':r['missing_constants']} for r in graph['roots']],
        'relevant_direct_edges':graph['relevant_direct_edges'],'missing_constants':[], 'source_pruning_performed':False}
    need(projection==expected_projection,'exact relevant projection of full graph')
    ti=read_json(DEPS/'constant-dependencies.transport-index.json')
    files={}
    for name,record in ti['files'].items():
        path=DEPS/name if (DEPS/name).is_file() else RESULT/name
        verify(path.read_bytes(),record,'dependency transport indexed file')
        files[name]=path.read_text()
    dep_payload=dict(transport,stage='dependencies',files=files,index=ti['files'])
    encoded=json.dumps(dep_payload,ensure_ascii=True,sort_keys=True,separators=(',',':'))
    need(binding(encoded.encode())['sha256']==ti['payload_json_sha256'],'exact un-emitted payload')
    actual_size=len(('H3_GLUE_DEPENDENCY_EVIDENCE_JSON='+encoded+'\n').encode())
    need(actual_size==ti['actual_transport_bytes']==1929299 and ti['maximum_transport_bytes']==1048576 and
         ti['within_limit'] is False,'actual bounded transport failure')
    tf=read_json(DEPS/'constant-dependencies.transport-failure.json')
    need(tf['transport_error']=="RuntimeError('text evidence exceeds the 1 MiB transport cap')" and
         tf['transport_changes_verdict'] is False,'preserved transport failure')
    need('RuntimeError: text evidence exceeds the 1 MiB transport cap' in log and
         'Process completed with exit code 1.' in log,'actual optional step failure log')
    roots=[{'root':r['root'],'relevant_constant_count':len(r['relevant_constants']),
            'reachable_constant_count':len(r['reachable_constants'])} for r in graph['roots']]
    review={
        'schema':'e1052-actual-conditional-glue-independent-review-v1','session_id':'sess-20261214-0606-b3e8',
        'reviewer':'/root/audit_prs','run_id':RUN,'job_id':JOB,'attempt':1,'source_commit':HEAD,
        'status':'CONDITIONAL_GLUE_VERIFIED_AND_ACTUAL_ARTIFACTS_AUTHENTICATED',
        'conditional_result':binding((RESULT/'conditional-glue.json').read_bytes()),
        'command_count_at_acceptance':16,'command_count_including_optional_tool':17,
        'raw_streams_authenticated':51,'actual_nonzero_checker_exits':0,
        'strict_modules_compiled_and_kernel_replayed':manifest['compile_order'],
        'named_axiom_reports_reparsed':14,'all_axioms_allowed':True,
        'kernel_replay_is_transitive_fresh_mode':False,'explicit_trust_zero_cli_flag_used':False,
        'native_module_objects_rehashed':5,'canonical_native_archive_entries_rehashed':24,
        'canonical_source_files_rehashed':15,'catalog_source_blob_pinned_but_not_retained_in_artifact':True,
        'actual_checked_module_sources_rehashed':5,'text_marker_files_authenticated':39,
        'artifacts':archive_records,'artifact_members':member_records,'command_resources':resource_records,
        'reparsed_axiom_reports':audits,'graph':{'output':graph_receipt['output'],'source':graph_receipt['source'],
            'roots':roots,'relevant_direct_edge_entries':len(graph['relevant_direct_edges']),
            'missing_constants':[],'projection_bytes':binding((DEPS/'constant-dependencies.relevant.json').read_bytes())},
        'optional_dependency_collection':{'actual_exit_code':0,'source_pruning_performed':False,
             'log_transport_status':'FAILED_EXPLICIT_1_MIB_CAP','required_bytes':1929299,'cap_bytes':1048576,
             'original_failure_preserved':True,'full_graph_recovered_from_authenticated_artifact':True},
        'original_mode_row_obligations':922,'concrete_row_closures_supplied':0,
        'all_original_row_premises_remain_explicit':True,'full_H3_proof':False,'stock_verdict':None,
        'new_Lean_execution_by_reviewer':False,'ref_writes':0,
    }
    (HERE/'review.json').write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:review[k] for k in ['status','run_id','command_count_at_acceptance','command_count_including_optional_tool',
        'raw_streams_authenticated','native_module_objects_rehashed','canonical_native_archive_entries_rehashed',
        'named_axiom_reports_reparsed','optional_dependency_collection']},indent=2))


if __name__=='__main__':
    main()
