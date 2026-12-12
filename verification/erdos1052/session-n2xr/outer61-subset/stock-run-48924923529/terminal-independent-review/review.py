#!/usr/bin/env python3
"""Independent read-only review of one completed Outer61 actual-fork stock artifact.

No archived code or shell trace is executed. Only the previously reviewed
diagnostics parser is run, after its complete file hash is checked.
"""
from __future__ import annotations
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile

OUT=Path(__file__).resolve().parent
WORK=OUT.parents[2]
PRE=OUT.parent/'outer61-independent-review'
SUPPORT=OUT
ART=WORK/'math-work/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48924923529'
RUN=48924923529
JOB=150472963785
WORKER='cef3d622e457234987c04b8fdce783efdab7878f'
BASE='3a940323db2da627117089ffd0895be86517d379'
FORK='5dd8a0aba524b192d578bdd835a4765744977a53'
FORK_TREE='05ca1320b99e68e147e58d29acb07ae4dd801ed0'
SOURCE='e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978'
BLOB='89999144a3303ebbb0bb440a00663fa657407a03'
TARGET='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2'
EXPECTED='OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2'
PARSER_SHA='c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb'
MANIFEST_SHA='3a42b25870ee318ea9ba9746567875d64e4d09fbbc53e5ae6daa63bf899b4980'
RUNTIME='/home/runner/work/math-work/math-work'

def need(ok,why):
    if not ok: raise ValueError(why)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def obj(p): return json.loads(p.read_bytes())

def review():
    worker=obj(SUPPORT/'immutable-worker-readbacks.json')
    need((worker['worker'],worker['run_id'],worker['job_id'])==(WORKER,RUN,JOB),'Independent worker IDs')
    independent={x['key']:x for x in worker['files']}
    pins=obj(ART/'audit/pins.json')
    need(sha((ART/'audit/pins.json').read_bytes())=='f8f8ae726d454760560e4de142d74fd2b2a92b8dfd0d5c1a59d41d06b6056e8d','Frozen transport pins')
    for key in ['workflow','driver','manifest','source']:
        row,pin=independent[key],pins[key]
        b=row['content'].encode()
        need(row['sha']==blob(b)==pin['git_blob'] and sha(b)==pin['sha256'] and len(b)==pin['bytes'],'Immutable file bytes: '+key)
        need(row['path']==pin['path'] and row['display_url']=='https://github.com/tharunekam/math-work/blob/'+WORKER+'/'+pin['path'],'Immutable file ref/path: '+key)
    manifest_bytes=independent['manifest']['content'].encode()
    manifest=json.loads(manifest_bytes)
    need(sha(manifest_bytes)==MANIFEST_SHA and manifest_bytes==(OUT.parent/'outer61-concrete-replay-review/replay-manifest.json').read_bytes(),'Previously reviewed manifest bytes')
    need((manifest['candidate_sha256'],manifest['candidate_git_blob'],manifest['candidate_bytes'])==(SOURCE,BLOB,457496),'Manifest source pins')
    need((manifest['upstream_base'],manifest['target'],manifest['expected_target'])==(BASE,TARGET,EXPECTED),'Manifest exact scope')
    need(manifest['source_checkpoint']=='46c480cb69b9f9e9f25e2e6d4659c3038ca9d212','Source checkpoint')
    need((manifest['submission_repository'],manifest['submission_commit'],manifest['expected_clean_tree'])==('tharunekam/open-math-agents',FORK,FORK_TREE),'Concrete actual-fork manifest bindings')

    own_canonical=obj(OUT.parent/'outer61-concrete-replay-review/canonical-readbacks.json')['readbacks']
    canonical={'canonical_base':BASE,
               'commit':json.loads(own_canonical['base']['result']['structuredContent']['content']),
               'root_tree':json.loads(own_canonical['root']['result']['structuredContent']['content']),
               'tools_tree':json.loads(own_canonical['tools']['result']['structuredContent']['content']),
               'data_tree':json.loads(own_canonical['data']['result']['structuredContent']['content']),
               'parent_import':own_canonical['prerequisite']['result']['structuredContent'],
               'exact_proof_absence':own_canonical['exact_proof']['result']}
    need(canonical['canonical_base']==canonical['commit']['sha']==BASE,'Independent canonical base')
    need(canonical['commit']['tree']['sha']==canonical['root_tree']['sha'],'Independent canonical root')
    need(not any(canonical[k].get('truncated') for k in ['root_tree','tools_tree','data_tree']),'Truncated canonical readback')
    root={x['path']:x for x in canonical['root_tree']['tree']}
    need(root['tools']['sha']==canonical['tools_tree']['sha'] and root['data']['sha']==canonical['data_tree']['sha'],'Canonical subtree linkage')
    canonical_blobs={'tools/'+x['path']:x['sha'] for x in canonical['tools_tree']['tree'] if x['type']=='blob'}
    canonical_blobs['data/catalog.json']=next(x['sha'] for x in canonical['data_tree']['tree'] if x['path']=='catalog.json')
    parent=canonical['parent_import']
    need(parent['sha']==blob(parent['content'].encode())=='a85f570615805b4f734d39b1c2969d3d8f81d114','Exact registered prerequisite')
    need(parent['display_url']=='https://github.com/lefttosolve2/open-math-agents/blob/'+BASE+'/'+pins['expected_import_path'],'Prerequisite canonical reference')
    need(canonical['exact_proof_absence']['isError'] and canonical['exact_proof_absence']['structuredContent']['error_code']=='NOT_FOUND','Exact base proof absence')

    run,jobs,meta=(obj(ART/p) for p in ['run-metadata.json','jobs-metadata.json','artifact-metadata.json'])
    need(run['id']==RUN and run['head_sha']==WORKER and run['run_attempt']==1,'Run identity/attempt')
    need(run['status']=='completed' and run['path']==pins['workflow']['path'] and run['event']=='push','Run terminal/path/event')
    need(jobs['total_count']==len(jobs['jobs'])==1,'Unexpected job set')
    job=jobs['jobs'][0]
    need(job['id']==JOB and job['run_id']==RUN and job['head_sha']==WORKER,'Exact job identity')
    need(job['status']=='completed' and job['name']=='exact_outer61','Job terminal/name')
    need(meta['workflow_run']['id']==RUN and meta['workflow_run']['head_sha']==WORKER,'Artifact run binding')
    need(meta['name']=='e1052-outer61-n2xr-'+WORKER and meta['expired'] is False,'Artifact name/expiration')
    zbytes=(ART/'artifact.zip').read_bytes()
    need(sha(zbytes)==meta['digest'].removeprefix('sha256:') and len(zbytes)==meta['size_in_bytes'],'GitHub ZIP digest/bytes')
    members={}
    with zipfile.ZipFile(ART/'artifact.zip') as z:
        infos=z.infolist()
        need(len(infos)<=64 and sum(x.file_size for x in infos)<=128*1024*1024,'ZIP bounded member count/expansion')
        for i in infos:
            p=PurePosixPath(i.filename)
            need(not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename and '\x00' not in i.filename,'Unsafe archive path')
            if i.is_dir(): continue
            need(stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG),'Nonregular ZIP member')
            need(i.file_size<=64*1024*1024 and re.fullmatch(r'[A-Za-z0-9_.-]+',i.filename),'Unexpected archive member')
            need(i.filename not in members,'Duplicate archive member')
            members[i.filename]=z.read(i)
    index_rows=json.loads(members['SHA256SUMS.json'])
    index={x['path']:x for x in index_rows}
    need(len(index)==len(index_rows) and set(index)==set(members)-{'SHA256SUMS.json'},'Exact index coverage')
    for name,b in members.items():
        need((ART/'archive'/name).read_bytes()==b,'Extraction not equal to original archive: '+name)
        if name!='SHA256SUMS.json':
            need(len(b)==index[name]['bytes'] and sha(b)==index[name]['sha256'],'Indexed member bytes: '+name)
    receipt=json.loads(members['receipt.json'])
    verdict=json.loads(members['verdict.json'])
    commands=json.loads(members['commands.json'])
    source=members['submission.lean']
    need(members['candidate-manifest.json']==manifest_bytes,'Archived immutable manifest')
    need(source==independent['source']['content'].encode(),'Archived immutable source')
    need((sha(source),blob(source),len(source))==(SOURCE,BLOB,457496),'Archived full source identity')
    need(source==(WORK/'math-work'/manifest['candidate_path']).read_bytes(),'Local candidate differs from archived source')
    original=(WORK/'math-work/verification/session-n2xr/fleet/outer61-audit/snapshot/Subset61.lean').read_bytes()
    need(blob(original)=='1018955de219b5e505dde4a9f782dcdc01ff3a71','Preserved original source')
    need(original.count(b'j<i')==1 and original.replace(b'j<i',b'j < i')==source,'Exactly the reviewed lexical edit')
    need((receipt['source_sha256'],receipt['proof_blob'],receipt['source_bytes'])==(SOURCE,BLOB,len(source)),'Receipt source identity')
    need(receipt['worker_head']==WORKER and receipt['base_commit']==BASE and receipt['target']==TARGET,'Receipt worker/base/target')
    need(receipt['session_id']==manifest['session_id']=='sess-20261211-2304-n2xr','Session identity')
    need(receipt['commands']==commands and receipt['verdict']==verdict,'Receipt duplicate values')
    need(receipt['verification_mode']=='submission_replay','Actual-fork receipt mode required')
    need((receipt['submission_repository'],receipt['submission_commit'],receipt['tested_commit'],receipt['expected_clean_tree'],receipt['tested_tree'])==('tharunekam/open-math-agents',FORK,FORK,FORK_TREE,FORK_TREE),'Exact tested actual-fork commit/tree')
    actual_binding={'mode':'submission_replay','repository':'tharunekam/open-math-agents','tested_commit':FORK,'tested_tree':FORK_TREE,'parents':[BASE],'diff':'A\t'+'proofs/'+TARGET+'.lean','proof_blob':BLOB,'proof_sha256':SOURCE,'proof_bytes':len(source),'canonical_objects':{'tools':'83f9c965455be41ed173b8ee5ab2ce9eae341a31','data/catalog.json':'9c9b1d20803851094031450fef9edfa7c1ff393a'}}
    need(json.loads(members['before-submission-binding.json'])==json.loads(members['after-submission-binding.json'])==receipt['submission_binding']==actual_binding,'Full actual-fork before/after binding equality')
    direct=obj(OUT.parent/'outer61-concrete-replay-review/fork-readbacks.json')
    direct_commit=json.loads(direct['commit']['result']['structuredContent']['content'])
    need(direct_commit['sha']==FORK and direct_commit['tree']['sha']==FORK_TREE and [x['sha'] for x in direct_commit['parents']]==[BASE],'Independent real fork commit/tree/sole parent')
    need(direct['source']['result']['structuredContent']['content'].encode()==source,'Independent full real fork source equality')
    prior_art=WORK/'math-work/verification/erdos1052/session-n2xr/outer61-subset/stock-run-48920464075'
    prior_receipt_raw=(prior_art/'archive/receipt.json').read_bytes();prior_receipt=json.loads(prior_receipt_raw)
    need((prior_art/'archive/submission.lean').read_bytes()==source,'Initial accepted source byte equality')
    need(sha(prior_receipt_raw)==manifest['initial_stock_acceptance']['receipt_sha256']=='895d63537fcf9c13f97f4286c6e53f27a200b0976596232b150372b3fe04463d','Raw initially accepted receipt')
    need(sha((prior_art/'artifact.zip').read_bytes())==manifest['initial_stock_acceptance']['artifact_sha256']=='24c46d49a05be4f78a7aef40e50761669b99d8a45cc4c40925b122d6621a8147','Original initially accepted ZIP')
    need(prior_receipt['exit_code']==0 and prior_receipt['verdict']['ok'] is True and prior_receipt['verdict']['verdict']=='accepted' and prior_receipt['worker_head']==manifest['initial_stock_acceptance']['worker_commit']=='7f59ad0ef7d5c223701d106d873b8eb8fcfacaf4','Initially accepted official verdict/worker')
    for key in ['formal_commit','mathlib_commit']:
        need(receipt[key]==manifest[key]==pins[key],'Dependency identity: '+key)
    for field,name in [('tested_commit','tested-commit'),('tested_tree','tested-tree'),('proof_blob','proof-blob')]:
        need(re.fullmatch(r'[0-9a-f]{40}',receipt[field]) and members[name].decode().strip()==receipt[field],'Staged Git identity: '+field)
    before,after=(json.loads(members[k]) for k in ['before-trusted-inputs.json','after-trusted-inputs.json'])
    need(before==after==receipt['trusted_inputs']==pins['trusted_inputs'],'Canonical inputs changed/unpinned')
    need(set(before)=={'tools/check.sh','tools/lint.py','tools/proof_checkout.py','tools/oma_guard.lean','tools/oma_stage.lean','data/catalog.json'},'Trusted input set')
    for key,row in before.items():need(row['git_blob']==canonical_blobs[key],'Canonical trusted blob: '+key)
    need(json.loads(members['checker-sha256.json'])=={k:v['sha256'] for k,v in before.items() if k.startswith('tools/')},'Staging checker hashes')
    need(manifest['known_canonical_checker_blobs']=={k:v['git_blob'] for k,v in before.items()},'Manifest trusted map')
    version=members['lean-version.stdout'].decode()
    need(version==receipt['lean_version'] and members['lean-version-install']==members['lean-version.stdout'],'Installed/used Lean equality')
    need('Lean (version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'Lean compiler identity')
    need(members['formal-pin.stdout'].decode().strip()==manifest['formal_commit'],'Formal checkout output')
    lint=json.loads(members['lint.stdout'])
    need(lint['ok'] and lint['target']==EXPECTED and lint['theorem']=='OMA.solution','Exact lint theorem')
    names=[c['name'] for c in commands]
    need(len(names)==len(set(names)) and names[:4]==['lean-version','formal-pin','lint','stock-check'],'Unique command prefix')
    need(names[4:] in [[],['canonical-prebuild'],['canonical-prebuild','stock-check-after-prebuild']],'Allowed command sequence')
    expected_commands={
        'lean-version':(['lean','--version'],RUNTIME+'/formal'),
        'formal-pin':(['git','rev-parse','HEAD'],RUNTIME+'/formal'),
        'lint':(['python3','-I','tools/lint.py','proofs/'+TARGET+'.lean','data/catalog.json'],RUNTIME+'/checker'),
        'canonical-prebuild':(['timeout','3600','lake','build',lint['imports']],RUNTIME+'/formal'),
        'stock-check':(['bash','-x','tools/check.sh','proofs/'+TARGET+'.lean',RUNTIME+'/results/verdict.json'],RUNTIME+'/checker')}
    stock=[]
    for c in commands:
        name=c['name']; expected=expected_commands['stock-check' if name.startswith('stock-check') else name]
        need(c['command']==expected[0] and c['cwd']==expected[1],'Exact command and cwd: '+name)
        need(type(c['exit_code']) is int and isinstance(c['seconds'],(int,float)) and c['seconds']>=0,'Command exit/duration: '+name)
        for stream in ['stdout','stderr']:need(sha(members[name+'.'+stream])==c[stream+'_sha256'],'Raw command stream: '+name+'.'+stream)
        if name.startswith('stock-check'):stock.append(c)
    need(all(c['exit_code']==0 for c in commands[:3]),'Preliminary command failure')
    need(stock[-1]['exit_code']==receipt['exit_code'],'Final stock exit differs')
    if 'canonical-prebuild' in names:
        initial=json.loads(members['initial-verdict.json'])
        need(stock[0]['exit_code']==2 and initial.get('verdict')=='fault' and initial.get('reason','').startswith('could not build imported module '),'Retry cause not allowed')
        if len(stock)==2:need(commands[names.index('canonical-prebuild')]['exit_code']==0 and stock[0]['command']==stock[1]['command'],'Retry without successful canonical build or altered command')

    raw_log=(ART/'job.log').read_bytes()
    loglines=[re.sub(r'^\d{4}-\d\d-\d\dT[0-9:.]+Z ?', '',line) for line in raw_log.decode().splitlines()]
    begin,end='BEGIN_E1052_N2XR_STOCK_RECEIPT','END_E1052_N2XR_STOCK_RECEIPT'
    need(loglines.count(begin)==loglines.count(end)==1,'Unique raw workflow receipt')
    i,j=loglines.index(begin),loglines.index(end)
    need(i<j and json.loads('\n'.join(loglines[i+1:j]))==receipt,'Original job log differs from archive receipt')
    parser=ART/'audit/parse_stock_diagnostics.py'
    need(sha(parser.read_bytes())==PARSER_SHA,'Previously reviewed diagnostic parser')
    parsed_run=subprocess.run(['python3',str(parser),str(ART/'archive'),'--expected-source-sha256',SOURCE],capture_output=True,check=True)
    parsed=json.loads(parsed_run.stdout)
    (OUT/'stock-parsed-independent.json').write_bytes(parsed_run.stdout)
    need(parsed['official_verdict']==verdict,'Parser changed official verdict')
    need(parsed['bindings']['external_source_pin_verified'] and parsed['bindings']['candidate_sha256']==SOURCE,'Parser external source binding')
    tm=parsed['trace_metadata']
    need(tm['submitted_file']=='proofs/'+TARGET+'.lean' and tm['theorem']=='OMA.solution','Trace exact target file/theorem')
    guard_command='#oma_guard proof OMA.solution '+EXPECTED
    need(tm['guard_command']==guard_command and re.fullmatch(r'OMA_AUDIT_[0-9a-f]{32}',tm['nonce']),'Trace guard/nonce')
    guard_bytes=(ART/'audit/canonical-oma_guard.lean').read_bytes()
    need(blob(guard_bytes)==before['tools/oma_guard.lean']['git_blob'] and sha(guard_bytes)==before['tools/oma_guard.lean']['sha256'],'Exact stock guard bytes')
    text=source.decode();lines=text.splitlines(keepends=True);imports=[]
    for line in lines:
        if line.startswith('import '):imports.append(line)
        else:break
    need(len(imports)==4 and all(re.fullmatch(r'import [A-Za-z0-9_.]+\n',line) for line in imports),'Frozen flat four-import source')
    need(text.count('\n')==len(text.splitlines())==4500,'Source line count')
    end_import=len(''.join(imports))-1
    guard_source=guard_bytes.decode();need(guard_source.startswith('import Lean\n'),'Canonical guard import')
    guard_body=guard_source.removeprefix('import Lean\n')
    generated=text[:end_import]+'\n'+guard_body+'\n'+text[end_import:]
    generated+='\n'+guard_command+'\n#print "'+tm['nonce']+'"\n#print axioms _root_.OMA.solution\n'
    after_line=text[:end_import].count('\n')+1;added=guard_body.count('\n')+2
    audit_line=generated.count('\n')
    layout={'source_lines':len(text.splitlines()),'import_count':len(imports),'after':after_line,'added':added,'threshold':after_line+added,'guard':audit_line-2,'nonce':audit_line-1,'axioms':audit_line,'generated_bytes':len(generated.encode()),'generated_sha256':sha(generated.encode())}
    need(tm['guard_insertion_after_line']==after_line and tm['guard_inserted_lines']==added and tm['source_line_mapping_threshold']==after_line+added and tm['audit_line']==audit_line,'Independently reconstructed dynamic trace layout')
    need(parsed['audit_observations']['expected_generated_lines']=={k:layout[k] for k in ['guard','nonce','axioms']},'Parser audit positions')
    source_review=obj(PRE/'source-review.json')
    need([x.rstrip('\n') for x in imports]==source_review['imports'],'Original four imports preserved')
    need(text.count('theorem OMA.solution')==1 and text.splitlines()[-2:]==[source_review['signature'],'  exact MathFleet.W406.Outer61Rows.witness'],'Original exact final theorem')
    need(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',text),'Unexpected forbidden source forms')
    messages=[]
    for row in parsed['records']:
        if row.get('message'):
            decoded=json.loads(row['raw_line'])
            need(decoded==row['message'],'Decoded raw diagnostic differs from parser record')
            messages.append(decoded)
    raw_messages=''.join(x['raw_line_with_ending'] for x in parsed['records'])
    need(raw_messages==parsed['raw_messages_text'] and sha(raw_messages.encode())==tm['raw_messages_sha256'],'Full raw diagnostic payload binding')
    def positioned(line):
        return [m for m in messages if m.get('fileName')==tm['generated_file'] and m.get('severity')=='information' and not m.get('caption') and m.get('pos')=={'line':line,'column':0}]
    guards,nonces,reports=(positioned(layout[k]) for k in ['guard','nonce','axioms'])
    axioms=None
    if len(reports)==1:
        match=re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]",reports[0].get('data','').strip())
        if match:axioms=sorted({x.strip() for x in match.group(1).replace('\n',' ').split(',') if x.strip()})
    accepted=verdict.get('verdict')=='accepted'
    if accepted:
        need(receipt['exit_code']==0 and verdict.get('ok') is True and verdict.get('polarity')=='proof','Invalid official acceptance')
        need(verdict['file']=='proofs/'+TARGET+'.lean' and verdict['target']==EXPECTED and verdict['theorem']=='OMA.solution','Exact official accepted theorem')
        need(run['conclusion']==job['conclusion']=='success','Accepted receipt in unsuccessful job')
        need(all(s['status']=='completed' and s['conclusion']=='success' for s in job['steps']),'Accepted job with failed/skipped step')
        need(parsed['summary']['unparsed_record_count']==0 and parsed['summary']['severity_counts'].get('error',0)==0,'Accepted result has errors/unparsed records')
        need(tm['lean_exit_code']==tm['checker_exit_code']==0 and tm['stock_axiom_scan_result']=='OK','Lean/stock audit did not pass')
        need(len(guards)==1 and guards[0]['data']=='OMA guard: ok','Exact position-bound statement guard')
        need(len(nonces)==1 and nonces[0]['data']==tm['nonce'],'Exact position-bound nonce')
        need(axioms is not None and set(axioms)<=set(['Classical.choice','Quot.sound','propext']),'Missing or nonstandard axioms')
    errors=[x for x in parsed['records'] if (x.get('message') or {}).get('severity')=='error']
    warnings=[x for x in parsed['records'] if (x.get('message') or {}).get('severity')=='warning']
    report={
        'session_id':'sess-20261211-2304-n2xr','reviewer':'submission_review','completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'review_status':'PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE' if accepted else 'AUTHENTICATED_OFFICIAL_NONACCEPTANCE',
        'official_verdict':verdict,'official_exit_code':receipt['exit_code'],'verification_mode':'submission_replay','actual_fork_binding':actual_binding,'actual_fork_binding_equal_before_after':True,'initial_source_byte_equal':True,'initial_receipt_sha256':sha(prior_receipt_raw),'regular_file_mode_enforced_by_authenticated_runner_success':accepted,
        'run_id':RUN,'job_id':JOB,'worker_commit':WORKER,'base_commit':BASE,'run_attempt':1,
        'artifact_id':meta['id'],'zip_bytes':len(zbytes),'zip_sha256':sha(zbytes),'zip_git_blob':blob(zbytes),'zip_members':len(members),'all_indexed_members_verified':len(index),
        'source_sha256':SOURCE,'source_bytes':len(source),'source_git_blob':BLOB,'manifest_sha256':sha(manifest_bytes),'receipt_sha256':sha(members['receipt.json']),
        'tested_commit':receipt['tested_commit'],'tested_tree':receipt['tested_tree'],'immutable_worker_inputs_verified':{k:independent[k]['sha'] for k in independent},
        'original_source_blob':blob(original),'only_reviewed_lexical_change':True,'canonical_parent_blob':parent['sha'],'canonical_tools_tree':canonical['tools_tree']['sha'],
        'canonical_trusted_inputs_unchanged':True,'raw_job_log_receipt_equal':True,'raw_job_log_sha256':sha(raw_log),
        'stock_commands_and_cwd':stock,'all_command_exit_codes':{c['name']:c['exit_code'] for c in commands},'canonical_prebuild_retry_used':'canonical-prebuild' in names,
        'lean_version':version.strip(),'formal_commit':manifest['formal_commit'],'mathlib_commit':manifest['mathlib_commit'],
        'independent_dynamic_source_layout':layout,'trace_metadata':tm,'parsed_summary':parsed['summary'],
        'position_bound_guard_messages':guards,'position_bound_nonce_messages':nonces,'position_bound_axiom_messages':reports,'reported_axioms':axioms,
        'errors':errors,'warnings':warnings,'exact_statement':{'type':EXPECTED,'import_blob':parent['sha'],'scope':'Only the registered H2 level-45 finite prime-61 witness with state (45,61,2,33554432,{13,19,43,61}).'},
        'limits':['This replay checks the real one-proof publication fork and its sole canonical parent; all exact before/after bindings must match.',
                 'The official unchanged stock verdict is authoritative. Byte preservation and static audits alone do not establish mathematical acceptance.',
                 'No full Erdős1052 solution, upstream PR, merge, or leaderboard credit is claimed.',
                 'This second review read the existing raw ZIP; it did not poll/download the run, execute trace/source data, launch Lean, or mutate remote/source/ownership state.']}
    (OUT/'independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['review_status','official_exit_code','tested_commit','tested_tree','zip_bytes','zip_sha256','parsed_summary','reported_axioms']},indent=2))

if __name__=='__main__':review()
