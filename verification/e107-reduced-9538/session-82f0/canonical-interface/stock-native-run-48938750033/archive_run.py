"""Losslessly archive the authenticated prototype for sess-20261211-2255-82f0.

Transport only: preserves original evidence; does not rerun Lean or the reader.
"""
from pathlib import Path
from datetime import datetime, timezone
import gzip
import hashlib
import json
import shutil
import zipfile

SESSION = 'sess-20261211-2255-82f0'
SRC = Path(__file__).resolve().parent
REPO = Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
DEST = REPO/'verification/e107-reduced-9538/session-82f0/canonical-interface/stock-native-run-48938750033'
READER = REPO/'verification/e107-reduced-9538/session-82f0/canonical-interface/independent-review/artifact-reader'
ZIP_SHA = '1bfde9d096d4761412b883a5f7f17df478ff3d20c8913bc9db38b0b473399efc'
ZIP_BYTES = 32328065
PART_BYTES = 8*1024*1024

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def file_fp(p):
    size=p.stat().st_size; h=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''): h.update(b);g.update(b)
    return {'bytes':size,'sha256':h.hexdigest(),'git_blob':g.hexdigest()}

def save(p,j):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes((json.dumps(j,indent=2,sort_keys=True)+'\n').encode())

audit=json.loads((SRC/'independent-audit.json').read_bytes())
assert file_fp(SRC/'independent-audit.json')['sha256']=='7e504b04b396b9bbd3531932cb7ef30bac3c10589d2f04cf5630dff0c0a2d477'
assert audit['complete'] is True and audit['failure'] is None and audit['checks']==1855
assert audit['stock_stages']==3 and audit['strict_compiler_passes']==audit['independent_kernel_passes']==4
assert audit['exact_type_checks']==3 and len(audit['public_axiom_reports'])==7
assert file_fp(READER/'audit_artifact.py')['sha256']=='f500569e3b1fef745bebc6292f316b97b63418db857610f3af4903564fb30c75'
original=file_fp(SRC/'original-artifact.zip')
assert original['sha256']==ZIP_SHA and original['bytes']==ZIP_BYTES
DEST.mkdir(parents=True,exist_ok=True)
for rel in ('independent-audit.json','job.log','archive_run.py'):
    shutil.copyfile(SRC/rel,DEST/rel)
for dirname in ('metadata','authenticated-text'):
    for p in sorted((SRC/dirname).rglob('*')):
        if p.is_file():
            q=DEST/p.relative_to(SRC);q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
parts=DEST/'original-artifact.parts';parts.mkdir(exist_ok=True)
rows=[];offset=0
with (SRC/'original-artifact.zip').open('rb') as f:
    while b:=f.read(PART_BYTES):
        name=f'part-{len(rows):03d}.bin'
        (parts/name).write_bytes(b)
        rows.append({'path':name,'offset':offset,**fp(b)});offset+=len(b)
assert len(rows)==4 and offset==ZIP_BYTES
h=hashlib.sha256();total=0
for row in rows:
    p=parts/row['path'];assert file_fp(p)=={k:row[k] for k in ('bytes','sha256','git_blob')}
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b);total+=len(b)
assert total==ZIP_BYTES and h.hexdigest()==ZIP_SHA
save(parts/'manifest.json',{
    'schema':'exact-original-artifact-binary-parts-v1','session':SESSION,
    'artifact_id':16602151839,'run_id':48938750033,'run_attempt':1,
    'original_name':'e107-canonical-82f0-48938750033-1.zip','original':original,
    'format':'Raw consecutive original ZIP bytes, no added headers or transformations.',
    'part_size_limit':PART_BYTES,'parts':rows,'reassembly_stream_verified':True,
})

# The accepted reader already streamed all checksummed result members. Reuse
# that immutable index; stream the remaining ZIP members to complete inventory.
known_rows=json.loads(gzip.decompress((SRC/'authenticated-text/member-identities.json.gz').read_bytes()))
known={x['path']:{k:x[k] for k in ('bytes','sha256','git_blob')} for x in known_rows}
index=[]
with zipfile.ZipFile(SRC/'original-artifact.zip') as z:
    candidates=[x.filename for x in z.infolist() if x.filename.endswith('/result/summary.json')]
    assert len(candidates)==1;prefix=candidates[0][:-len('summary.json')]
    for info in z.infolist():
        rel=info.filename[len(prefix):] if info.filename.startswith(prefix) else None
        if rel in known:
            identity=known[rel];assert identity['bytes']==info.file_size
        else:
            size=info.file_size; hh=hashlib.sha256();gg=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
            with z.open(info) as f:
                for b in iter(lambda:f.read(1024*1024),b''):hh.update(b);gg.update(b)
            identity={'bytes':size,'sha256':hh.hexdigest(),'git_blob':gg.hexdigest()}
        index.append({'path':info.filename,'compressed_bytes':info.compress_size,
                      'compression':info.compress_type,'crc32':f'{info.CRC:08x}',
                      'directory':info.is_dir(),**identity})
assert len(index)==audit['zip_members']==234
(DEST/'zip-member-index.json.gz').write_bytes(gzip.compress((json.dumps(index,sort_keys=True)+'\n').encode(),mtime=0))
summary=json.loads((DEST/'authenticated-text/summary.json').read_bytes())
native=[]
for module,state in summary['native'].items():
    native.append({'module':module,'source':state['source'],
                   'object_files':len(state['objects']),
                   'object_and_sidecar_bytes':sum(r['bytes'] for r in state['objects'].values()),
                   'compiler_seconds':state['compiler']['seconds'],'kernel_seconds':state['kernel']['seconds']})
save(DEST/'resource-profile.json',{
    'session':SESSION,'run_id':48938750033,'actual_head':'6e714464e24b10cc610fdd752cf16570c902bac6',
    'commands':audit['commands'],'native_modules':native,
    'total_recorded_command_seconds':sum(c['seconds'] for c in audit['commands']),
    'maximum_measured_command_rss_kib':max(c['max_rss_kib'] for c in audit['commands']),
    'measurement_scope':'Actual /usr/bin/time -v for each whole wrapped command; not a prediction for larger packets.',
    'native_objects_extracted':False,
})
save(DEST/'archive-verification.json',{
    'session':SESSION,'observed_utc':datetime.now(timezone.utc).isoformat(),
    'status':'AUTHENTICATED_PROTOTYPE_PASS_ORIGINAL_BYTES_PRESERVED',
    'run_id':48938750033,'job_id':150518332557,'workflow_id':450765358,'attempt':1,
    'activation_head':'6e714464e24b10cc610fdd752cf16570c902bac6',
    'source_checkpoint':'2720cdf5de5da3114b8afa16fbe5079000549311',
    'reader_checkpoint':'b25049a4fc9f8e108305cb6525d6209186641926',
    'original_artifact':original,'part_count':4,'part_stream_reassembly_verified':True,
    'all_zip_members_indexed':234,'checksummed_result_members':222,
    'reader_static_assertion_sites':100,'reader_evaluated_assertions':1855,
    'retained_original_text_members':64,
    'audit':file_fp(DEST/'independent-audit.json'),
    'raw_summary':file_fp(DEST/'authenticated-text/summary.json'),
    'reader':file_fp(READER/'audit_artifact.py'),
    'zip_member_index':file_fp(DEST/'zip-member-index.json.gz'),
    'scope':'Genuine canonical conditional root interface, singleton21/rest child reduction, and sample21 leaf.',
    'stock_stages':3,'strict_compiler_fresh_kernel_pairs':4,'exact_type_examples':3,'named_axiom_audits':7,
    'canonical_ancestors':6,'trusted_upstream_files':98,
    'new_lean_execution_by_auditor':False,'native_objects_extracted':False,
    'root_problem_proved':False,'all_990_canonical_leaves_proved':False,'publication_performed':False,
})

readme='''# E107 canonical prototype: authenticated acceptance

Session: sess-20261211-2255-82f0

Run 48938750033, attempt 1, job 150518332557, workflow 450765358,
activation 6e714464e24b10cc610fdd752cf16570c902bac6.

The independently reviewed, unchanged 100-check reader authenticated the
original artifact with 1,855 evaluated assertions. All three stock stages,
four strict compiler/fresh-kernel pairs, three exact-type examples, and seven
ordered named axiom reports passed. Only propext, Classical.choice, and
Quot.sound occur in these reports. The six genuine canonical ancestors,
all 98 trusted upstream files, runtime pins, controls and candidate bytes match.

This proves the conditional canonical root interface, the singleton-21/rest
child reduction, and sample 21. It does not prove all 990 leaves or the full
registered problem and performs no publication.

The historical checked upstream pin remains e1153699066dbbc514af8075a7af96bf1d6ac733.
The separate current-main comparison documents identical mathematical inputs
and the invoked checker closure, while two unused orchestration files changed.

The original 32,328,065-byte artifact is stored as four raw consecutive parts
under original-artifact.parts/ to fit the connector transport bound. Their
concatenation has SHA256
1bfde9d096d4761412b883a5f7f17df478ff3d20c8913bc9db38b0b473399efc.
No ZIP member or native object was rewritten. The full ZIP member index and
part manifest bind every original byte. Native objects were only streamed
inside the ZIP for hashing; no object was extracted into the workspace.

The accepted reader and exact source inputs are in the sibling
independent-review/artifact-reader/ directory, durably recorded at b25049a4.
The original 64 retained textual members are byte-preserved in
authenticated-text/. The job.log file is the connector's decoded GitHub job
log; original command stdout/stderr/resources remain in the ZIP and raw tree.

To reconstruct the original artifact for another audit, concatenate part-000.bin
through part-003.bin in manifest order and verify its size and SHA256 before
running the frozen reader. It accepts the reconstructed ZIP plus --metadata
metadata/ and --sources ../independent-review/artifact-reader/sources/.
The supplied raw summary and independent audit preserve the exact scope limits.
'''
(DEST/'README.md').write_text(readme)
files=[p for p in sorted(DEST.rglob('*')) if p.is_file() and p.name!='staging-manifest.json']
manifest={'session':SESSION,'status':'AUTHENTICATED_PROTOTYPE_PASS_READY_FOR_NATIVE_READBACK',
          'run_id':48938750033,'archive_root':str(DEST.relative_to(REPO)),
          'files':[{'path':str(p.relative_to(REPO)),**file_fp(p)} for p in files]}
save(DEST/'staging-manifest.json',manifest)
save(SRC/'archive-ready.json',{'session':SESSION,'repository':str(REPO),
    'manifest':{'path':str((DEST/'staging-manifest.json').relative_to(REPO)),**file_fp(DEST/'staging-manifest.json')},
    'file_count_excluding_manifest':len(files),'archive_bytes':sum(p.stat().st_size for p in files),
    'original_zip_cache_retained':str(SRC/'original-artifact.zip'),
    'retire_cache_only_after_native_part_reassembly_readback':True})
print((SRC/'archive-ready.json').read_text())
