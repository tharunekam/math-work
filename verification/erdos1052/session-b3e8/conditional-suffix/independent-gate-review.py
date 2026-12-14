#!/usr/bin/env python3
"""Independent conditional gate source and bounded transport review; no Lean job."""
import ast
import contextlib
import copy
import hashlib
import io
import json
import re
import shutil
import tempfile
from pathlib import Path
import yaml

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]


def bind(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def main():
    driver=(HERE/'gate-check.py').read_bytes()
    manifest_bytes=(HERE/'gate-manifest.json').read_bytes()
    workflow_bytes=(HERE/'gate-workflow.yml').read_bytes()
    require(bind(driver)['git_blob']=='d337574bc13c70ba9f58f4f1eb299f5f4e9a9d53','final immutable driver')
    require(bind(manifest_bytes)['git_blob']=='149d7551d85d79a89f540131b1664032d8d8b1b9','final immutable manifest')
    require(bind(workflow_bytes)['git_blob']=='123092e78b0ee74caa3410f5ca71975a6061c3cc','final immutable workflow')
    manifest=json.loads(manifest_bytes)
    tree=ast.parse(driver)
    package={
        'check.py':driver,
        'generate.py':(ROOT/'h3-work/runtime_review/conditional_suffix/generate.py').read_bytes(),
        'manifest.json':(HERE/'manifest.json').read_bytes(),
        'H3ConditionalSuffixB3e8.lean':(HERE/'H3ConditionalSuffixB3e8.lean').read_bytes(),
        'ConditionalSuffixContractB3e8.lean':(HERE/'ConditionalSuffixContractB3e8.lean').read_bytes(),
    }
    require(set(package)==set(manifest['package_files']),'complete five pinned package files')
    for name,data in package.items():
        require(bind(data)==manifest['package_files'][name],'exact package bytes '+name)
        if name.endswith('.py'):
            ast.parse(data)
    require(bind(workflow_bytes)['sha256']==manifest['workflow_sha256'],'workflow SHA256')
    prior=json.loads((ROOT/'h3-work/glue-result-49236918837/result/manifest.json').read_bytes())
    for key in ['upstream_commit','formal_commit','mathlib_commit','lean_version','lean_commit','lean_archive_sha256',
                'required_type','required_module','upstream_inputs']:
        require(manifest[key]==prior[key],'accepted canonical/runtime pin '+key)
    selected=[]
    for n in tree.body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in
                {'TABLES','COUNTS','CONTRACT_NAMESPACE','CONTRACT_HEADER'} for t in n.targets):
            selected.append(n)
        if isinstance(n,ast.FunctionDef) and n.name in {'need','literal_contract','write_json','collect'}:
            selected.append(n)
    env={'hashlib':hashlib,'json':json,'re':re,'Path':Path}
    exec(compile(ast.Module(body=selected,type_ignores=[]),'<reviewed pure contract and transport functions>','exec'),env)
    contract,records,audits=env['literal_contract']((ROOT/'h3-inputs/H3Prefix0366.lean').read_bytes())
    require(contract==package['ConditionalSuffixContractB3e8.lean'],'independently constructed exact contract')
    require(len(records)==24 and sum(r['length'] for r in records)==922,'all literal target values')
    require(audits==manifest['required_axiom_reports']['ConditionalSuffixContractB3e8'] and len(audits)==27,'all contract audits')
    for name in manifest['compile_order']:
        text=package[name+'.lean'].decode()
        names=[line.removeprefix('#print axioms ') for line in text.splitlines() if line.startswith('#print axioms ')]
        require(names==manifest['required_axiom_reports'][name],'exact source-bound named audits')
    require(sum(len(x) for x in manifest['required_axiom_reports'].values())==32,'32 total audits')
    workflow=yaml.load(workflow_bytes,Loader=yaml.BaseLoader)
    require(set(workflow['on'])=={'push'},'push-only event')
    require(workflow['on']['push']['branches']==['swarm/problem-Erdos1052.erdos_1052'],'owned branch')
    require(set(workflow['on']['push']['paths'])=={
        manifest['workflow_path'], *[manifest['package_path']+'/'+name for name in [
        'check.py','gate-manifest.json','generate.py','manifest.json','H3ConditionalSuffixB3e8.lean','ConditionalSuffixContractB3e8.lean']]},'isolated owned trigger paths')
    require(workflow['permissions']=={'contents':'read'} and workflow['concurrency']['cancel-in-progress']=='false','read-only/no cancellation')
    steps=workflow['jobs']['conditional-prefix']['steps']
    for step in steps:
        if 'run' in step and not step['run'].endswith(' collect'):
            require('continue-on-error' not in step,'proof stage cannot ignore errors')
        if step.get('uses','').startswith('actions/checkout@'):
            require(step['uses']=='actions/checkout@11d5960a326750d5838078e36cf38b85af677262' and
                    step['with']['persist-credentials']=='false','pinned read-only checkout')
    collector=[s for s in steps if s.get('run','').endswith(' collect')]
    require(len(collector)==1 and collector[0]['if']=='always()' and collector[0]['continue-on-error']=='true',
            'transport separate from acceptance')
    require(steps[-1]['if']=='always()' and steps[-1]['uses']=='actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02',
            'full artifacts preserved on every outcome')

    # Reproduce the observed oversized case using actual retained raw streams,
    # including curl carriage returns. Only the fixture ledger's file routing
    # is rebound; it is explicitly labelled as a transport test, not a proof.
    actual=ROOT/'h3-work/glue-result-49236918837/result'
    directory=Path(tempfile.mkdtemp(prefix='transport-fixture-',dir=HERE))
    commands=json.loads((actual/'commands.json').read_bytes())
    fixture_commands=[]
    original_bytes={}
    for command in commands:
        if command['name'] not in {'canonical-build','canonical-no-build','download-compiler'}:
            continue
        row=copy.deepcopy(command)
        for field in ['stdout','stderr','resources']:
            name=Path(command[field]['path']).name
            data=(actual/name).read_bytes()
            (directory/name).write_bytes(data)
            original_bytes[name]=data
            row[field]['path']=str(directory/name)
        fixture_commands.append(row)
    (directory/'commands.json').write_text(json.dumps(fixture_commands,indent=2,sort_keys=True)+'\n')
    (directory/'ConditionalSuffixContractB3e8.lean').write_bytes(contract)
    (directory/'status.json').write_text(json.dumps({'status':'TRANSPORT_TEST_ONLY_NOT_A_PROOF',
                                                  'actual_Lean_commands_run':0})+'\n')
    (directory/'unicode.json').write_bytes(json.dumps({'label':'∀ x, x = x; é; 𝛼'},ensure_ascii=False).encode())
    env['RESULT']=directory.resolve()
    stdout=io.StringIO()
    with contextlib.redirect_stdout(stdout):
        env['collect']()
    lines=stdout.getvalue().splitlines()
    index_marker='H3_CONDITIONAL_SUFFIX_EVIDENCE_INDEX_JSON='
    chunk_marker='H3_CONDITIONAL_SUFFIX_EVIDENCE_CHUNK_JSON='
    require(lines[0].startswith(index_marker),'one chunk index first')
    index=json.loads(lines[0][len(index_marker):])
    require(len(lines)==index['part_count']+1,'complete emitted chunk count')
    parts=[]
    max_line=0
    for i,line in enumerate(lines[1:]):
        require(line.startswith(chunk_marker),'expected chunk marker')
        raw_record=line[len(chunk_marker):]
        part=json.loads(raw_record)
        data=part.pop('data').encode('ascii')
        require(part==index['parts'][i] and part['part_index']==i,'unique contiguous index')
        require(part['start_byte']==sum(map(len,parts)),'exact byte offset')
        require(part['chunk_bytes']==len(data) and part['chunk_sha256']==hashlib.sha256(data).hexdigest(),'exact chunk bytes/hash')
        require(part['envelope_bytes']==index['envelope_bytes'] and part['envelope_sha256']==index['envelope_sha256'],'common envelope binding')
        require(len(data)<=200000 and len(raw_record.encode('ascii'))<=1000000,'per-chunk bounds')
        max_line=max(max_line,len(raw_record.encode('ascii')))
        parts.append(data)
    envelope=b''.join(parts)
    require(len(envelope)==index['envelope_bytes'] and hashlib.sha256(envelope).hexdigest()==index['envelope_sha256'],'reassembled full envelope')
    require(1000000<len(envelope)<=16000000,'actual formerly failing oversize case')
    decoded=json.loads(envelope)
    for path in directory.iterdir():
        if path.name=='evidence-chunk-index.json':
            continue
        require(decoded[path.name].encode()==path.read_bytes(),'lossless original file '+path.name)
    for name,data in original_bytes.items():
        require(decoded[name].encode()==data,'original actual raw stream '+name)
    evidence=json.loads(decoded['evidence-transport.json'])
    require(evidence['validated_command_streams']==9,'all actual-derived raw stream bindings')
    payload_without_index=dict(decoded)
    del payload_without_index['evidence-transport.json']
    canonical=json.dumps(payload_without_index,sort_keys=True,ensure_ascii=True,separators=(',',':')).encode('ascii')
    require(len(canonical)==evidence['indexed_payload_bytes'] and hashlib.sha256(canonical).hexdigest()==evidence['indexed_payload_sha256'],
            'canonical payload index hash')
    for name,record in evidence['files'].items():
        actual_meta=bind(decoded[name].encode())
        require(all(actual_meta[k]==v for k,v in record.items()),'every indexed text file binding')
    report={
        'schema':'e1052-conditional-prefix-gate-independent-review-v2','session_id':'sess-20261214-0606-b3e8',
        'reviewer':'/root/audit_prs','status':'SOURCE_AND_TRANSPORT_REVIEW_PASSED_ACTUAL_LEAN_GATE_PENDING',
        'driver':bind(driver),'workflow':bind(workflow_bytes),'manifest':bind(manifest_bytes),
        'literal_contract':bind(contract),'original_literal_values':922,'original_literal_table_equalities':24,
        'exact_named_axiom_targets':32,'isolated_contract_reconstruction_byte_identical':True,
        'all_package_pins_match':True,'Python_AST_and_workflow_YAML_valid':True,
        'manual_proof_control_review':['exact event repository/branch/head and owned Git blob checks',
            'immutable original/numeric/canonical/formal/mathlib/runtime inputs',
            'reversible source regeneration and full original literal contract byte equality',
            'fresh module directory and absent native object before strict compile',
            'one thread, synchronous elaboration, warnings as errors, no-M historical Mathlib policy',
            'actual1200-second process wrapper and zero exits for both compiles and both independent replays',
            'source-position32 named approved-axiom reports before conditional acceptance',
            'object hashes before/after replay and source/runtime byte pins',
            'transport and unconditional artifacts separated from proof acceptance'],
        'transport_test':{'scope':'Fixture uses exact actual successful build/download streams; only command file routing is rebased.',
            'fixture_directory':str(directory),'actual_Lean_commands_run':0,'envelope_bytes':len(envelope),
            'chunks':len(parts),'max_json_record_bytes':max_line,'raw_streams_restored':9,
            'all_file_bytes_restored':True,'carriage_returns_and_Unicode_preserved':True,
            'all_chunk_and_envelope_and_file_hashes_match':True,'envelope_sha256':hashlib.sha256(envelope).hexdigest()},
        'original_RowsClosed_assumption_retained':True,'concrete_row_proofs_supplied':0,'full_H3_proof':False,
        'stock_verdict':None,'actual_conditional_proof_gate_pending':True,'ref_writes':0}
    (HERE/'gate-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ['status','driver','workflow','manifest','literal_contract','transport_test']},indent=2))


if __name__=='__main__':
    main()
