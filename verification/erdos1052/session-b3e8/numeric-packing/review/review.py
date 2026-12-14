#!/usr/bin/env python3
"""Independent source and control review of the finite BPE numeric gate. No Lean."""
import ast
import hashlib
import json
import re
import subprocess
from pathlib import Path
import yaml

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PEER=ROOT/'h3-work/runtime_review/packing_gate'


def need(ok,message):
    if not ok:raise RuntimeError(message)


def bind(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def main():
    driver=(PEER/'check.py').read_bytes()
    manifest_bytes=(PEER/'manifest.json').read_bytes()
    workflow=(HERE/'workflow.yml').read_bytes()
    need(bind(driver)['git_blob']=='c2bfbc9f419f7967acb10cedc186b750418d56a5','immutable BPE driver')
    need(bind(manifest_bytes)['git_blob']=='8fce0571d3ba108ae529889f3adbf5fe19b960d1','immutable BPE manifest')
    need(bind(workflow)['git_blob']=='89f99d3173fa7b3001f878f37099f41dd2268762','immutable workflow')
    manifest=json.loads(manifest_bytes)
    need(bind(driver)['sha256']==manifest['driver_sha256'] and bind(workflow)['sha256']==manifest['workflow_sha256'],'driver/workflow source pins')
    source_bytes={p.name:p.read_bytes() for p in (PEER/'sources').iterdir()}
    need(set(source_bytes)==set(manifest['sources']),'exact five-source set')
    for name,data in source_bytes.items():need(bind(data)==manifest['sources'][name],'complete source byte binding '+name)
    need(bind(source_bytes['NumericPackingB3e8.lean'])['git_blob']=='3ba56d287e9309a21af20f82983e90f38a411521','unchanged root helper')
    need(bind(source_bytes['NumericPackingContractsB3e8.lean'])['git_blob']=='1478d917d14cf190e9cf9d884f07859f71190eee','unchanged root scalar proofs')
    need(source_bytes['PureNumericDefault.lean']==(ROOT/'h3-inputs/PureNumericDefault.lean').read_bytes(),'unchanged original numeric core')
    tree=ast.parse(driver)
    selected=[]
    constant_names={'NAMESPACE','ORDER','TABLE_NAMES','TABLE_LENGTHS','CORE_SHA','CORE_BLOB','CONS_CONGR','PACKING_HELPER_TEMPLATE'}
    functions={'need','digest','sha','git_blob','record','table_source','literal','inspect_sources','make_tables','make_table_contracts','make_type_guard'}
    for n in tree.body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in constant_names for t in n.targets):selected.append(n)
        if isinstance(n,ast.FunctionDef) and n.name in functions:selected.append(n)
    env={'hashlib':hashlib,'json':json,'re':re,'Path':Path,'MANIFEST':manifest}
    exec(compile(ast.Module(body=selected,type_ignores=[]),'<reviewed pure source inspectors and constructors>','exec'),env)
    inspected,encoded,originals=env['inspect_sources'](PEER/'sources')
    guard=env['make_type_guard'](encoded,originals).encode()
    need(guard==(PEER/'NumericPackingTypeGuardB3e8.lean').read_bytes(),'exact deterministic generated type guard')
    need(bind(guard)['git_blob']=='5ca1543cab8ff44f37a4043efd2c0d628f851d9a' and bind(guard)['sha256']==manifest['type_guard_sha256'], 'type guard full byte identity')
    need(len(guard)==manifest['type_guard_bytes']==427748,'full type guard byte count')
    need(inspected['all_original_Nat_values_equal'] and inspected['scalar_identity_count']==922 and inspected['table_identity_count']==24,'source inspector exact coverage')

    # Independently reconstruct the dictionary and token arithmetic without
    # calling the gate's evaluator. All original literals come from core.
    helper=source_bytes['NumericPackingB3e8.lean'].decode()
    literal=re.findall(r'let z := \((0x[0-9a-f]+) >>>',helper)
    need(len(literal)==1,'one dictionary constant')
    dictionary=int(literal[0],16)
    entries=[]
    for i in range(512):
        item=(dictionary//(2**(36*i)))%(2**36)
        length,payload=item%16,item//16
        need(1<=length<=8 and payload<16**length,'bounded dictionary entry')
        entries.append((payload,length))
    table_pattern=r'^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]'
    original_tables=re.findall(table_pattern,source_bytes['PureNumericDefault.lean'].decode(),re.M)
    packed_tables=re.findall(table_pattern,source_bytes['NumericPackingTablesB3e8.lean'].decode(),re.M)
    need([n for n,_ in original_tables]==[n for n,_ in packed_tables]==env['TABLE_NAMES'],'same original24 names/order')
    independent=[];tokens=[];offset=0
    for (name,original_body),(_,packed_body),length in zip(original_tables,packed_tables,env['TABLE_LENGTHS']):
        old=[int(v.strip(),16) for v in original_body.split(',')]
        new=packed_body.split(',')
        need(len(old)==len(new)==length,'exact original table partition')
        for expected,expression in zip(old,new):
            match=re.fullmatch(r'\s*d\s+(0x[0-9a-f]+)\s*',expression)
            need(match is not None,'pure Nat expression only')
            n=int(match[1],16);word=n;pieces=[]
            while word>1:
                token=word%512;word//=512
                payload,digits=entries[token]
                pieces.append(format(payload,'0'+str(digits)+'x'))
            need(word==1,'exact leading1 sentinel')
            digits=''.join(reversed(pieces))
            value=int(digits,16)
            need(value==expected==originals[offset],'independent complete original literal value')
            need(len(pieces)<=n.bit_length(),'structural fuel not exhausted')
            independent.append(value);tokens.append(len(pieces));offset+=1
    need(len(independent)==922,'independent exact922 cardinality')
    need(len(re.findall(r'^example : ',guard.decode(),re.M))==946 and
         len(re.findall(r'^example \(mode : WitegForest.Mode\) \(ws : List Nat\) :',guard.decode(),re.M))==24,
         'all922 scalar,24 table and24 arbitrary original-checker rewrite examples')
    need('set_option autoImplicit false' in guard.decode() and 'sorry' not in guard.decode(),'explicit exact guard scope')
    # The private helper proves function congruence solely by equality induction.
    need(env['CONS_CONGR'].strip().endswith('cases hab\n  cases hcd\n  rfl'),'constructive exact cons congruence proof')
    need(hashlib.sha256(env['CONS_CONGR'].encode()).hexdigest()==manifest['private_congruence_helper_sha256'],'cons congruence pin')

    # Previously accepted numeric command execution/timeout logic is unchanged.
    prior=subprocess.check_output(['git','-C',str(ROOT/'math-work'),'show',
        'd4fce856ac3b981e2bccf41f52c8d9082863ca50:verification/erdos1052/session-b3e8/numeric-suffix/check.py'])
    need(bind(prior)['git_blob']=='9741009846a2aaddc1a889e70e22683ed427c68c','accepted old numeric driver pin')
    old_funcs={n.name:n for n in ast.parse(prior).body if isinstance(n,ast.FunctionDef)}
    new_funcs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    unchanged=[]
    for name in ['need','digest','sha','git_blob','record','write_json','git','command','literal']:
        need(ast.dump(new_funcs[name])==ast.dump(old_funcs[name]),'unchanged accepted control function '+name)
        unchanged.append(name)
    need(manifest['timeout_seconds']==600 and manifest['strict_compile_flags']==
        ['--trust=0','-j1','-DElab.async=false','-DwarningAsError=true','-M3500'],'unchanged strict flags and real wall timeout')
    need(manifest['lean_archive_sha256']=='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' and
         manifest['lean_version']=='4.33.1' and manifest['lean_commit']=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6','official exact runtime pins')
    need(manifest['required_total_axiom_report_count']==970 and manifest['all_reported_axiom_sets_must_be_empty'] is True,'exact empty-axiom gate')
    workflow_data=yaml.load(workflow,Loader=yaml.BaseLoader)
    need(set(workflow_data['on'])=={'push'} and workflow_data['on']['push']['branches']==[manifest['branch']],'owned push event')
    need(workflow_data['permissions']=={'contents':'read'} and workflow_data['concurrency']['cancel-in-progress']=='false','read-only isolated job')
    expected_paths={manifest['workflow_path'],manifest['package_path']+'/check.py',manifest['package_path']+'/manifest.json',
                    *[manifest['package_path']+'/sources/'+n for n in source_bytes]}
    need(set(workflow_data['on']['push']['paths'])==expected_paths,'exact package-only triggers')
    steps=workflow_data['jobs']['exact-values']['steps']
    for s in steps:
        if 'run' in s and not s['run'].endswith(' collect'):need('continue-on-error' not in s,'proof stages may not ignore failure')
    collect=[s for s in steps if s.get('run','').endswith(' collect')]
    need(len(collect)==1 and collect[0]['if']=='always()' and collect[0]['continue-on-error']=='true','transport does not affect proof verdict')
    need(steps[-1]['if']=='always()' and steps[-1]['uses']=='actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02','all actual artifacts preserved')
    report={'schema':'e1052-bpe-numeric-gate-independent-source-review-v1','session_id':'sess-20261214-0606-b3e8',
        'reviewer':'/root/audit_prs','status':'SOURCE_AND_GATE_REVIEW_PASSED_ACTUAL_HOSTED_GATE_PENDING',
        'driver':bind(driver),'manifest':bind(manifest_bytes),'workflow':bind(workflow),'type_guard':bind(guard),
        'sources':{n:bind(b) for n,b in source_bytes.items()},
        'independently_decoded_original_values':922,'exact_original_table_partitions':24,
        'dictionary_entries':512,'maximum_pattern_digits':8,'max_encoded_tokens':max(tokens),
        'all_input_expressions_are_pureNat':True,'all_sources_match_immutable_Git_blobs':True,
        'all_original_scalar_proof_types_and_order_match':True,'all24_table_proofs_reconstructed_from_exact_scalar_indices':True,
        'typeguard_bytes_independently_reproduced':True,'typeguard_examples':{'scalar':922,'table':24,'unchanged_verify_rewrite':24},
        'unchanged_accepted_control_functions':unchanged,'original_numeric_driver':bind(prior),
        'manual_control_review':['exact repository/branch/event HEAD and per-owned-file Git source binding',
            'archive-byte hash/size, exact Lean version/commit and retained executable identity',
            'fresh six-module compile order, strict trust0/sync/warnings/one-thread/M3500 flags',
            '600-second process-group timeout and real exit/spawn/termination outcomes',
            '970 exact-source-position named empty-axiom reports required after actual strict compiles',
            'independent kernel replay per module and object hashes before/after replay',
            'incremental objects record actual compile and replay status, without premature success',
            'complete raw stream hashes verified before bounded200k numbered chunks;16MB total envelope',
            'all full artifacts retained on success or failure; evidence transport separate from acceptance'],
        'source_option_note':'Unchanged root helper/scalar source keeps maxHeartbeats0; actual compile/kernel execution remains bounded by the existing600-second external deadline. No fresh upstream-stock eligibility is claimed.',
        'Lean_commands_run':0,'row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None,'ref_writes':0}
    (HERE/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ['status','driver','manifest','workflow','type_guard','independently_decoded_original_values','exact_original_table_partitions','Lean_commands_run']},indent=2))


if __name__=='__main__':main()
