#!/usr/bin/env python3
"""Narrow independent correspondence review of an existing public E64 filing."""
from pathlib import Path
import base64, datetime, hashlib, json, subprocess, zipfile

OUT=Path(__file__).resolve().parent
WORK=OUT.parents[2]
P=WORK/'math-work/verification/session-n2xr/publication/filing-reconciliation'
ART=WORK/'math-work/verification/session-n2xr/stock-run-48915412494'
TARGET='proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean'
SHA='3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409'
BLOB='39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5'
COMMIT='fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab'
TREE='93b024d561903560899db51c1c3c3cc7d8654b81'
BASE='c222c2e6059b7489cb6a4632beb43a73ba3f210b'
ENV='09b7bcfda92fe8b3095ed966'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def obj(name):return json.loads((P/name).read_bytes())
def need(ok,why):
    if not ok:raise ValueError(why)

initial_hashes={f.name:sha(f.read_bytes()) for f in P.iterdir() if f.is_file()}
source=(P/'accepted-fork-source.lean').read_bytes()
need((len(source),sha(source),blob(source))==(523692,SHA,BLOB),'Complete accepted source identity')
api=obj('accepted-fork-source-api-readback.json')
need(api['ref']==COMMIT and api['repository']=='tharunekam/open-math-agents' and api['proof_path']==TARGET,'Immutable API reference')
need(api['sha']==BLOB and api['content_complete'] is True and api['display_url']=='https://github.com/tharunekam/open-math-agents/blob/'+COMMIT+'/'+TARGET,'Complete API metadata')
zbytes=(ART/'artifact.zip').read_bytes()
need(sha(zbytes)=='5190e92bd7e68e5fab5ef47535c90fd521488ff003e38b753bb7b5c3fafe37ff','Previously authenticated original stock ZIP')
with zipfile.ZipFile(ART/'artifact.zip') as z:
    need(source==z.read('submission.lean'),'Source not identical to accepted original archive')
    for n in ['receipt.json','verdict.json']:
        need(z.read(n)==(P/('accepted-stock-'+n)).read_bytes(),'Original raw stock member: '+n)
receipt,verdict=obj('accepted-stock-receipt.json'),obj('accepted-stock-verdict.json')
need(receipt['verification_mode']=='submission_replay' and receipt['tested_commit']==COMMIT and receipt['tested_tree']==TREE and receipt['base_commit']==BASE,'Actual accepted fork binding')
need(receipt['source_sha256']==SHA and receipt['proof_blob']==BLOB and receipt['source_bytes']==len(source),'Raw accepted receipt source')
need(receipt['exit_code']==0 and receipt['verdict']==verdict and verdict['ok'] is True and verdict['verdict']=='accepted' and verdict['file']==TARGET and verdict['errors']==[],'Official raw acceptance')
binding=receipt['submission_binding']
need(binding['parents']==[BASE] and binding['diff']=='A\t'+TARGET and binding['proof_blob']==BLOB and binding['proof_sha256']==SHA and binding['proof_bytes']==len(source),'Actual one-proof submission binding')
live,env=obj('e64-live-receipt.json'),obj('live-envelope.json')
need(live['seq']==85121 and live['path']==TARGET and live['submission']=='/api/submissions/'+ENV,'Exact public receipt')
need(env['id']==ENV and env['handle']==live['handle']=='tharunekam','Envelope attribution')
need(env['state']=='live' and live['state']=='queued','Observed ingress states')
entries=[e for e in env['receipts'] if e['path']==TARGET]
need(len(entries)==1,'Unique exact envelope file')
entry=entries[0]
need(entry['seq']==85121 and entry['gitBlob']==BLOB and entry['sha256']==SHA and entry['submission']==ENV,'Entry source correspondence')
need(entry['receivedAt']==live['receivedAt']==env['received_at']=='2026-12-12T02:49:46.553Z' and entry['state']=='queued','Receipt time/state')
fields=live['line'].split(' ')
need(fields==['r1','85121',entry['receivedAt'],'tharunekam',TARGET,BLOB,SHA,ENV,entry['sigDigest'],entry['prevHash']],'Receipt canonical line fields')
need(sha(live['line'].encode())==live['entryHash']==entry['entryHash'],'Receipt entry hash')
manifest_line='file '+TARGET+' '+BLOB+' '+SHA
manifest=env['manifest'].encode()
need(env['manifest'].splitlines().count(manifest_line)==1 and sum(l.startswith('file '+TARGET+' ') for l in env['manifest'].splitlines())==1,'Unique signed exact source line')
need((P/'manifest.txt').read_bytes()==manifest and (P/'signature.sshsig').read_bytes()==env['signature'].encode(),'Original signed payload bytes')
decoded=base64.b64decode(''.join(l for l in env['signature'].splitlines() if not l.startswith('-----')),validate=True)
need(decoded.startswith(b'SSHSIG') and sha(decoded)==entry['sigDigest'],'Decoded public signature digest')
signature=subprocess.run(['ssh-keygen','-Y','check-novalidate','-n','lefttosolve-submit','-s',str(P/'signature.sshsig')],input=manifest,capture_output=True)
need(signature.returncode==0 and signature.stderr==b'','Public embedded-key signature check')
for name in ['e64-live-receipt','live-envelope']:
    http=obj(name+'-http.json');raw=(P/(name+'.json')).read_bytes()
    need(http['status']==200 and http['bytes']==len(raw) and http['sha256']==sha(raw),'Frozen HTTP response binding: '+name)
queue_http=obj('signed-queue-http.json');need(queue_http['http_status']==200 and sha(queue_http['body'].encode())==queue_http['sha256'],'Exact signed-queue snapshot')
queue=json.loads(queue_http['body'])
need(queue['enabled'] is True and queue['live'] is True and queue['earliest'][TARGET]=={'seq':85121,'handle':'tharunekam','receivedAt':entry['receivedAt']},'Observed signed-queue exact entry')
need(env['files']==env['accepted']==3 and env['rejected']==[],'Ingress count')
for name,digest in initial_hashes.items():need(sha((P/name).read_bytes())==digest,'Input modified during read-only review: '+name)
report={
 'reviewer':'submission_review','session_id':'sess-20261211-2304-n2xr','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'review_status':'PASS_EXISTING_SIGNED_FILING_EQUALS_ACCEPTED_EXACT_FORK_SOURCE',
 'receipt_id':85121,'submission_id':ENV,'path':TARGET,'observed_publication_status':'SUBMITTED_QUEUED',
 'source_bytes':len(source),'source_sha256':SHA,'source_git_blob':BLOB,'accepted_fork_commit':COMMIT,'accepted_fork_tree':TREE,'canonical_base':BASE,
 'complete_immutable_fork_source_matches_original_accepted_zip':True,'raw_stock_receipt_exit':receipt['exit_code'],'raw_stock_verdict':verdict['verdict'],'accepted_stock_run':48915412494,
 'original_zip_sha256':sha(zbytes),'entry_hash':entry['entryHash'],'decoded_signature_digest':sha(decoded),'unique_signed_manifest_line':manifest_line,
 'independent_signature_check':{'command':['ssh-keygen','-Y','check-novalidate','-n','lefttosolve-submit','-s','signature.sshsig'],'exit_code':signature.returncode,'stdout':signature.stdout.decode(),'stderr':signature.stderr.decode(),'manifest_sha256':sha(manifest),'account_key_ownership_independently_verified':False},
 'input_hashes':initial_hashes,'no_input_file_changed':True,
 'limitations':['This independently reviews existing frozen public snapshots; it makes no new network request and does not assert a later queue state.',
                'Envelope accepted=3 counts ingress files; the E64 receipt is still queued. Server proof-processing acceptance and upstream merge are not observed.',
                'The SSH signature validates against its embedded public key. Independent association of that public key with the GitHub account was not checked.',
                'The preserved native raw-source HTTP429 is a failed transport attempt. Full GitHub connector source bytes, their immutable reference metadata, and equality with the original accepted stock ZIP establish this correspondence.',
                'Scope is only the bounded E64 parent. Child PR259847, other envelope files, all peer claims and proof credits are unchanged.',
                'No filing, polling, download, Lean run, credential access, remote mutation or publication-owner change was performed by this review.']}
(OUT/'independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['review_status','receipt_id','observed_publication_status','source_bytes','source_sha256','entry_hash','independent_signature_check']},indent=2))
