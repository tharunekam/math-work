#!/usr/bin/env python3
"""Independently reconcile hosted row receipts; no Lean execution or archive writes."""
import ast
import contextlib
import hashlib
import io
import json
import re
import zipfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ACTUAL=ROOT/'h3-work/rows706-708-b3e8/actual'


def require(ok,message):
    if not ok:
        raise RuntimeError(message)


def binding(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def same(data,meta):
    b=binding(data)
    return all(b[k]==v for k,v in meta.items() if k in b)


def theorem_type(text,name):
    match=re.search(r'\btheorem\s+'+name+r'\s*:\s*([\s\S]*?)\s*:=',text)
    require(match is not None,'explicit theorem '+name)
    s=match[1].replace('WitegForest.Mode.ordinary','.ordinary')
    for ns in ['WitegRejectedCover.','WitegNumericInstructions.','WitegForest.']:
        s=s.replace(ns,'')
    return re.sub(r'\s+','',s)


def main():
    ours=json.loads((HERE/'rows706-708-log-auth.json').read_bytes())
    external=json.loads((ACTUAL/'external-authenticated.json').read_bytes())
    frozen_bytes=(ROOT/'h3-inputs/manifest.json').read_bytes()
    require(binding(frozen_bytes)['git_blob']=='495b38b277d8e9a0689fa1be8b8db3977455877b','immutable original row manifest')
    frozen=json.loads(frozen_bytes)
    # The previously reviewed archive authenticator is replayed with its only
    # write helper replaced by a strict read-only existing-byte comparison.
    authenticator_source=(ACTUAL/'authenticate_archives.py').read_bytes()
    tree=ast.parse(authenticator_source)
    replacement=ast.parse('''def put(path,data):
 require(path.is_file() and not path.is_symlink(), "existing ordinary audit output")
 require(path.read_bytes()==data,"read-only audit reproduction differs: "+str(path))
''').body[0]
    tree.body=[replacement if isinstance(n,ast.FunctionDef) and n.name=='put' else n for n in tree.body]
    ast.fix_missing_locations(tree)
    output=io.StringIO()
    env={'__file__':str(ACTUAL/'authenticate_archives.py'),'__name__':'independent_readonly_review'}
    with contextlib.redirect_stdout(output):
        exec(compile(tree,'<reviewed actual archive authenticator, read-only output mode>','exec'),env)
    reproduced=json.loads(output.getvalue())
    reports=[]
    for row,segments,count,axioms in [(706,27,69,50),(708,27,69,50)]:
        key=str(row)
        record=ours['rows'][key]
        ext=external['rows'][key]
        peer=json.loads((ACTUAL/f'row{row}'/'archive-authentication.json').read_bytes())
        require(reproduced[key]==peer,'byte-reproduced complete peer report')
        require(record['head']==external['control_commit']=='77ea723ef5d737cd4e48dcd518d3c2649f85d307','actual own API head')
        require(record['conclusion']=='success' and record['event']=='push' and record['run_attempt']==1,'actual API success')
        require(record['log_sha256']==ext['joblog_sha256'] and record['log_bytes']==ext['joblog_bytes'],'same independently fetched full job log')
        for path,meta in record['textIndex'].items():
            require(meta==ext['fileIndex'][path],'independent transported text metadata')
        for path,meta in record['sourceIndex'].items():
            require(all(meta[k]==v for k,v in ext['sourceIndex'][path].items()),'independent transported source metadata')
        api=record['artifacts'][0]
        archive=(ACTUAL/f'row{row}.zip').read_bytes()
        require(len(archive)==api['size_in_bytes'] and hashlib.sha256(archive).hexdigest()==api['digest'].split(':')[1],
                'independent actual API ZIP identity')
        require(api['workflow_run']['head_sha']==record['head'] and api['workflow_run']['id']==record['run'],'artifact source event')
        inventory=json.loads((ACTUAL/f'row{row}'/'member-inventory.json').read_bytes())
        z=zipfile.ZipFile(ACTUAL/f'row{row}.zip')
        require(set(z.namelist())==set(inventory),'exact unique artifact member inventory')
        for name,meta in inventory.items():
            require(same(z.read(name),meta),'independent actual member hash '+name)
        def obj(name):return json.loads(z.read(name))
        pipeline=obj('pipeline-result.json'); result=obj('verification/result.json'); manifest=obj('source-manifest.json')
        require(pipeline==record['pipeline'],'pipeline matches own actual log marker')
        require(pipeline['status']==result['status']=='passed' and pipeline['commands_passed']==count and
                len(result['axiom_reports'])==axioms,'exact actual proof counts')
        original=dict(frozen['rows'][row],packet_index=row)
        require(pipeline['row']==original,'all original frozen row fields')
        require(pipeline['segments']==segments,'actual segment count')
        require(same(z.read('verification/result.json'),peer['canonical_result']),'canonical result receipt')
        require(same(z.read('source-manifest.json'),peer['source_manifest']),'canonical source manifest receipt')
        command_records=obj('verification/commands.json')
        boot_records=obj('bootstrap-receipts/commands.json')
        peaks=[]
        for directory,commands in [('verification',command_records),('bootstrap-receipts',boot_records)]:
            for command in commands:
                data=z.read(directory+'/'+command['resources']['path'])
                samples=[json.loads(line) for line in data.splitlines() if line.strip()]
                sampled=max([s['rss_bytes'] for s in samples],default=0)
                require(sampled==command['peak_sampled_group_rss_bytes'],'real sample maximum agrees with command')
                require(command['exit_code']==0 and command['failure_reason'] is None and
                        command['status']=='passed','actual process success')
                if directory=='verification':peaks.append(sampled)
        require(max(peaks)==peer['max_proof_group_rss_bytes'],'actual maximum proof RSS')
        require(len(command_records)==count and len(boot_records)==8,'all actual command records')
        require(sum(c['elapsed_seconds'] for c in command_records)==peer['sum_proof_command_seconds'],'actual elapsed totals')
        runtime=obj('runtime-manifest.json')
        snapshots=[pipeline['runtime_checked_before_generation'],result['runtime_before'],result['runtime_after']]
        def identity(snapshot):return {k:v for k,v in snapshot.items() if k!='checked_utc'}
        require(identity(snapshots[0])==identity(snapshots[1])==identity(snapshots[2]),'unchanged runtime all three phases')
        require(len({f['path'] for f in runtime['files']})==len(runtime['files'])==17505,'unique complete runtime inventory')
        binaries={f['path']:f.get('sha256') for f in runtime['files'] if f['path'] in {'bin/lean','bin/leanchecker'}}
        require(binaries==snapshots[0]['binary_sha256'],'binary inventory matches pinned runtime receipts')
        data=obj(f'bootstrap/row{row}-cursors.json')
        generated=obj(f'bootstrap/row{row}-generated-manifest.json')
        packed=int(original['certificate'],16)
        word=packed>>7; digits=[]
        while word:
            if word&1:digits.append(8);word>>=1
            else:digits.append(1 if word&2 else 0);word>>=2
        code=0
        for digit in reversed(digits):code=digit+9*code
        require((data['row'],data['w'],data['e'],data['mode'],data['position'],data['packed'])==
                (row,original['base'],53,'ordinary',original['original_index'],packed),'original generator target')
        require(data['cutoff']==2**(packed%128) and data['actions']==len(digits)==generated['encoded_actions'],'exact packed cutoff/actions')
        require(data['cursors'][0]==[[[55,{'lower':2048,'tags':[31,223,607],'ratio':[1,1]}]],code],'complete original initial cursor')
        require(data['cursors'][-1]==[[],0] and len(data['cursors'])==segments+1,'exact literal terminal cursor')
        for i,cursor in enumerate(data['cursors']):
            require(cursor[1]==code//(9**min(32*i,len(digits))),'exact remaining code cursor')
        require(generated['pending_counts']==[len(c[0]) for c in data['cursors']],'complete pending frontier lengths')
        source=z.read('proof-source/'+manifest['inputs'][0]['path']).decode()
        guard=z.read(f'verification/project/review/Row{row}Contract.lean').decode()
        for name in ['position','accepted','closed']:
            require(theorem_type(source,name)==theorem_type(guard,name+'_exact'),'original literal exact theorem '+name)
        require(result['sources_before']==result['sources_after']==result['snapshot_sources_after'],'identical source snapshots')
        require(result['stock_checker_verdict'] is None and pipeline['whole_H3_proved'] is False,'finite exact-row scope')
        reports.append({'row':row,'run_id':record['run'],'job_id':record['job'],'claim_commit':external['claim_commit'],
            'control_commit':record['head'],'original_row':original,'actual_segments':segments,'proof_commands':count,
            'bootstrap_commands':8,'raw_command_streams':3*(count+8),'axiom_reports':axioms,
            'native_objects':len(result['objects']),'members_rehashed':len(inventory),
            'text_transport_files':len(record['textIndex']),'source_transport_files':len(record['sourceIndex']),
            'source_transport_chunks':record['source_chunks'],'maximum_proof_sampled_RSS_bytes':max(peaks),
            'canonical_result':binding(z.read('verification/result.json')),'source_manifest':binding(z.read('source-manifest.json')),
            'literal_original_position_acceptance_and_semantics_confirmed':True,
            'original_seed_cutoff_all_actions_and_terminal_cursor_confirmed':True,
            'runtime_all_three_phase_identities_match':True,'read_only_full_archive_auditor_reproduction_matches':True,
            'artifact':{'id':api['id'],**binding(archive)},'full_H3_proof':False,'stock_verdict':None})
    final={'schema':'e1052-two-row-independent-actual-review-v1','session_id':'sess-20261214-0606-b3e8',
           'reviewer':'/root/audit_prs','prelaunch_independent_source_review_git_blob':'c69e892e8de8f43167a8d4384349ce5d66a2b321','status':'BOTH_ACTUAL_EXACT_ROW_PROOFS_AND_ALL_RECEIPTS_AUTHENTICATED',
           'reviewed_and_readonly_reproduced_archive_authenticator':binding(authenticator_source),
           'rows':reports,'new_Lean_jobs':0,'ref_writes':0,
           'full_compiler_archive_redownloaded_by_reviewer':False,
           'runtime_limit':'Actual pinned verifier validates complete official-release runtime before generation and before/after proof; reviewer rechecks its inventory and all retained receipts, not all3GB of runtime binaries.'}
    (HERE/'rows706-708-actual-review.json').write_text(json.dumps(final,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':final['status'],'rows':[{k:r[k] for k in ['row','proof_commands','raw_command_streams','axiom_reports','native_objects','actual_segments','maximum_proof_sampled_RSS_bytes']} for r in reports]},indent=2))


if __name__=='__main__':
    main()
