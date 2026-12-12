#!/usr/bin/env python3
"""Read-only concrete Outer61 fork and filled replay-manifest review."""
from pathlib import Path
import datetime, hashlib, json, zipfile
import jsonschema
OUT=Path(__file__).resolve().parent
WORK=OUT.parents[2]
SUB=WORK/'math-work/verification/erdos1052/session-n2xr/outer61-subset'
DRAFT=SUB/'publication-draft'
ART=SUB/'stock-run-48920464075'
PRE=OUT.parent/'outer61-independent-review'
BASE='3a940323db2da627117089ffd0895be86517d379'
COMMIT='5dd8a0aba524b192d578bdd835a4765744977a53'
TREE='05ca1320b99e68e147e58d29acb07ae4dd801ed0'
BLOB='89999144a3303ebbb0bb440a00663fa657407a03'
SOURCE='e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978'
CLAIM='0fa00c4aa2f4644371183ecc94a5ea1b1e267c98'
TARGET='proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def obj(p):return json.loads(p.read_bytes())
def need(ok,why):
    if not ok:raise ValueError(why)
def api(row):
    need(not row['result'].get('isError'),'Failed required API read')
    return json.loads(row['result']['structuredContent']['content'])

canonical=obj(OUT/'canonical-readbacks.json')['readbacks'];fork=obj(OUT/'fork-readbacks.json')
base=api(canonical['base']);root=api(canonical['root']);tools=api(canonical['tools']);data=api(canonical['data'])
need(base['sha']==BASE and base['tree']['sha']==root['sha'],'Canonical base/root identity')
need(not any(x.get('truncated') for x in [root,tools,data]),'Truncated canonical metadata')
rt={x['path']:x for x in root['tree']}
need(rt['tools']['sha']==tools['sha']=='83f9c965455be41ed173b8ee5ab2ce9eae341a31','Canonical tools linkage')
need(rt['data']['sha']==data['sha']=='5830d85bc1e58a2bf0ed553f725d1fe3efd1589d','Canonical data linkage')
prereq=canonical['prerequisite']['result']['structuredContent'];pbytes=prereq['content'].encode()
need(prereq['sha']==blob(pbytes)=='a85f570615805b4f734d39b1c2969d3d8f81d114','Required import exact bytes')
absence=canonical['exact_proof']['result']
need(absence['isError'] and absence['structuredContent']['error_code']=='NOT_FOUND','Exact base proof absence')
commit,comparison,froot=api(fork['commit']),api(fork['compare']),api(fork['root'])
need(commit['sha']==COMMIT and [p['sha'] for p in commit['parents']]==[BASE] and commit['tree']['sha']==TREE==froot['sha'],'Fork commit/tree/sole parent')
need(api(fork['ref'])['object']['sha']==api(obj(OUT/'final-ref.json'))['object']['sha']==COMMIT,'Bracketed fork ref stability')
need(not froot.get('truncated'),'Fork root not complete')
fr={x['path']:x for x in froot['tree']}
need(set(fr)==set(rt),'Unexpected root path addition/removal')
changed=[p for p in rt if any(rt[p][k]!=fr[p][k] for k in ['sha','mode','type'])]
need(changed==['proofs'],'Fork changed non-proof root entry')
need((comparison['status'],comparison['ahead_by'],comparison['behind_by'],comparison['total_commits'])==('ahead',1,0,1),'Comparison commit range')
need(comparison['base_commit']['sha']==comparison['merge_base_commit']['sha']==BASE and [c['sha'] for c in comparison['commits']]==[COMMIT],'Comparison ancestry')
need(len(comparison['files'])==1,'More than one changed file')
file=comparison['files'][0]
need((file['filename'],file['status'],file['sha'],file['additions'],file['deletions'])==(TARGET,'added',BLOB,4500,0),'Exact one added proof')
sr=fork['source']['result']['structuredContent'];source=sr['content'].encode()
need(sr['sha']==blob(source)==BLOB and sha(source)==SOURCE and len(source)==457496,'Complete immutable fork source')
need(sr['display_url']=='https://github.com/tharunekam/open-math-agents/blob/'+COMMIT+'/'+TARGET,'Source immutable fork URL')
need(source==(ART/'archive/submission.lean').read_bytes()==(WORK/'math-work/lemmas/E1052Outer61N2xr/Outer61Subset.lean').read_bytes(),'Fork bytes differ from accepted source')

manifest_bytes=(DRAFT/'replay-manifest.json').read_bytes();manifest=json.loads(manifest_bytes)
need((len(manifest_bytes),sha(manifest_bytes),blob(manifest_bytes))==(3517,'3a42b25870ee318ea9ba9746567875d64e4d09fbbc53e5ae6daa63bf899b4980','4f72aafcd30fe8fc4fac5a0e7aada8b1a6989b9b'),'Frozen concrete manifest identity')
schema_bytes=(DRAFT/'replay-manifest.schema.json').read_bytes()
need(sha(schema_bytes)=='830b6c9a6ca8bd6e6ed0dc70c0b282d011f49f63f99d1425d30e609b789669dc','Previously reviewed manifest schema')
jsonschema.Draft202012Validator(json.loads(schema_bytes),format_checker=jsonschema.FormatChecker()).validate(manifest)
original=obj(ART/'archive/candidate-manifest.json')
mutable={'upstream_base','status'}
need(all(manifest[k]==v for k,v in original.items() if k not in mutable),'Original source/checker/scope/attribution metadata changed')
added=set(manifest)-set(original)
need(added=={'submission_repository','submission_commit','expected_clean_tree','initial_stock_acceptance','fresh_base_observation'},'Unexpected new manifest fields')
need(manifest['upstream_base']==BASE and manifest['submission_repository']=='tharunekam/open-math-agents' and manifest['submission_commit']==COMMIT and manifest['expected_clean_tree']==TREE,'Real replay mode bindings')
critical={'tools/'+x['path']:x['sha'] for x in tools['tree'] if x['type']=='blob'}
critical['data/catalog.json']=next(x['sha'] for x in data['tree'] if x['path']=='catalog.json')
need(all(critical[k]==v for k,v in manifest['known_canonical_checker_blobs'].items()),'Fresh canonical checker/catalog identities')
initial_receipt_bytes=(ART/'archive/receipt.json').read_bytes();initial=json.loads(initial_receipt_bytes)
verdict=obj(ART/'archive/verdict.json');initial_meta=obj(ART/'artifact-metadata.json')
zbytes=(ART/'artifact.zip').read_bytes()
need(sha(zbytes)=='24c46d49a05be4f78a7aef40e50761669b99d8a45cc4c40925b122d6621a8147' and initial_meta['digest']=='sha256:'+sha(zbytes),'Actual original initial ZIP')
with zipfile.ZipFile(ART/'artifact.zip') as z:
    need(z.read('receipt.json')==initial_receipt_bytes and z.read('submission.lean')==source,'Initial raw archive evidence')
need(initial['exit_code']==0 and initial['verdict']==verdict and verdict['ok'] is True and verdict['verdict']=='accepted','Actual initial official acceptance')
acceptance={'run_id':48920464075,'worker_commit':initial['worker_head'],'receipt_sha256':sha(initial_receipt_bytes),'artifact_sha256':sha(zbytes),'official_verdict':verdict['verdict'],'exit_code':initial['exit_code'],'source_sha256':SOURCE}
need(manifest['initial_stock_acceptance']==acceptance,'Filled metadata does not match raw initial accepted evidence')
second=obj(OUT.parent/'outer61-initial-artifact-review/independent-review.json')
need(second['review_status']=='PASS_AUTHENTICATED_INITIAL_STOCK_ACCEPTANCE' and second['receipt_sha256']==acceptance['receipt_sha256'] and second['zip_sha256']==sha(zbytes),'Independent acceptance packet binding')
fresh=manifest['fresh_base_observation']
need(fresh['commit']==manifest['upstream_base']==BASE and fresh['exact_target_absent'] is True and fresh['required_import_git_blob']==prereq['sha'],'Fresh-base exact values')
inputs_bytes=(SUB/'publication/replay-inputs.json').read_bytes();inputs=json.loads(inputs_bytes)
binding_bytes=(SUB/'publication/fork-binding.json').read_bytes();binding=json.loads(binding_bytes)
need(inputs['publication_claim_commit']==CLAIM and inputs['initial_stock_acceptance']==acceptance and inputs['binding']==binding,'Concrete publication claim/acceptance packet')
need(binding['commit']==COMMIT and binding['tree']==TREE and binding['sole_parent']==BASE and binding['source_blob']==BLOB and binding['source_sha256']==SOURCE and binding['source_bytes']==len(source),'Root binding differs from independent evidence')
need(binding['actual_fork_replay_accepted'] is False,'Premature actual-fork acceptance metadata')
workflow=(DRAFT/'erdos1052-outer61-n2xr-publication-draft.yml').read_bytes();driver=(DRAFT/'check-publication-replay.py').read_bytes()
need(sha(workflow)=='279f727e4d29a3bad783fcc0425f81eb0a941a01506ac4c1c6f8a8bb9d919d74' and blob(workflow)=='77da804a472f511460894724f0505a49cb0efe31','Reviewed replay workflow changed')
need(sha(driver)=='f7929c231a40f7de7e6f51f8e0eb9c43a6b165871f53f345b6a3b47fb5428ac4' and blob(driver)=='6860ed0107c947b0bd159e51b76d546fcb5a81bf','Reviewed replay driver changed')
need('"100644 blob "+m["candidate_git_blob"]' in workflow.decode(),'Required exact regular-mode activation gate missing')
need((DRAFT/'replay-manifest.json').read_bytes()==manifest_bytes and (SUB/'publication/replay-inputs.json').read_bytes()==inputs_bytes and (SUB/'publication/fork-binding.json').read_bytes()==binding_bytes,'Input changed during read-only review')
for name,b in [('replay-manifest.json',manifest_bytes),('root-replay-inputs.json',inputs_bytes),('root-fork-binding.json',binding_bytes)]:
    (OUT/name).write_bytes(b)
report={
 'session_id':'sess-20261211-2304-n2xr','reviewer':'submission_review','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'review_status':'PASS_CONCRETE_FORK_AND_FILLED_REPLAY_MANIFEST_PREFLIGHT','actual_fork_replay_accepted':False,
 'publication_claim_commit':CLAIM,'repository':'tharunekam/open-math-agents','branch':'submission/erdos1052-outer61-sess-20261211-2304-n2xr',
 'commit':COMMIT,'tree':TREE,'sole_parent':BASE,'proof_path':TARGET,'source_sha256':SOURCE,'source_git_blob':BLOB,'source_bytes':len(source),
 'one_commit_one_added_proof':True,'all_nonproof_root_entries_identical':True,'complete_source_equals_initial_accepted_archive':True,
 'required_import_blob':prereq['sha'],'canonical_tools_tree':tools['sha'],'canonical_data_tree':data['sha'],'five_checker_blobs_and_catalog_unchanged':True,
 'manifest':{'bytes':len(manifest_bytes),'sha256':sha(manifest_bytes),'git_blob':blob(manifest_bytes),'schema_valid':True,'initial_fields_preserved_except':sorted(mutable),'added_fields':sorted(added)},
 'initial_acceptance_authenticated_against_original_raw_artifact':acceptance,'fresh_base_observation':fresh,
 'reviewed_harness_bytes_unchanged':{'workflow_sha256':sha(workflow),'driver_sha256':sha(driver)},
 'proof_mode_gate':{'expected':'100644','enforced_before_stock_by_reviewed_workflow':True,'independent_api_tree_mode_observed':False,'limitation':'An ancillary exact proofs-subtree metadata fetch returned Transport closed; no claim of successful API mode read is made. The real replay must pass its existing exact git ls-tree mode/blob gate.'},
 'limits':['This preflight verifies concrete immutable source/fork/manifest bindings, not the outcome of a future actual-fork run.',
           'Actual-fork acceptance requires the unchanged official stock verdict, exact tested commit/tree, and before/after submission bindings on this real fork.',
           'Fresh-base metadata is substantiated at the stated frozen canonical commit; no global latest-main or filing-absence claim is made.',
           'No source, harness policy, shared state, remote ref, workflow launch, or ownership state was changed by this reviewer.']}
(OUT/'independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['review_status','commit','tree','sole_parent','source_sha256','manifest','proof_mode_gate']},indent=2))
