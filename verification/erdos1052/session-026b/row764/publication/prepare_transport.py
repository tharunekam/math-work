#!/usr/bin/env python3
"""Bind the accepted sealed-RAM transport to one actual immutable row764 run."""
import ast, hashlib, json, re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
OLD=ROOT.parent/'row759/publication/authenticate_in_memory.py'
pins=json.loads((ROOT/'publication/actual-run-pins.json').read_text())
assert pins['run_id']==49270745870 and pins['job_id']==151588099051
assert pins['workflow_commit']=='dd18efa2d746c04efdf34cf3e921fd02c356181f'
assert pins['source_commit']=='1f75f9a1e01aaaa0dbe494e5a2203f8e31d7cfa4'
for key in ['workflow_commit','source_commit','evidence_commit']:assert re.fullmatch('[0-9a-f]{40}',pins[key])
for key in ['outer_sha256','archive_sha256']:assert re.fullmatch('[0-9a-f]{64}',pins[key])
for key in ['artifact_id','outer_bytes','archive_bytes']:assert type(pins[key]) is int and pins[key]>0
raw=OLD.read_bytes();assert hashlib.sha256(raw).hexdigest()=='eb2a92a7503e9bd4801dfd129d454eb7dc65a5fde3156c4a82d84ace861c2366'
s=raw.decode()
def assign(name,value):
    global s
    matches=[n for n in ast.parse(s).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
    assert len(matches)==1,name
    n=matches[0];lines=s.splitlines(keepends=True);lines[n.lineno-1:n.end_lineno]=[name+' = '+repr(value)+'\n'];s=''.join(lines)
for name,key in [('RUN','run_id'),('JOB','job_id'),('WORKFLOW','workflow_commit'),('SOURCE','source_commit'),('EVIDENCE','evidence_commit'),
 ('ARTIFACT','artifact_id'),('ZIP_SIZE','outer_bytes'),('ZIP_SHA','outer_sha256'),('TAR_SIZE','archive_bytes'),('TAR_SHA','archive_sha256')]:assign(name,pins[key])
reader=ROOT/'authentication/authenticate.py';reader_sha=hashlib.sha256(reader.read_bytes()).hexdigest()
assert reader_sha=='9961a35cfedd64bc6d3a679da295b0ba4c55fcce6e437872938dded9fe412b00'
assign('READER_SHA',reader_sha)
assign('TAR_SUFFIX','verification/erdos1052/session-026b/row764/runs/49270745870-1/row764-complete.tar.gz')
for old,new in [("output = ROOT / 'runs/49260701083-1'","output = ROOT / 'runs/49270745870-1'"),
 ("'row759-native-49260701083'","'row764-native-49270745870'")]:
    assert s.count(old)==1;s=s.replace(old,new)
assert 'row759' not in s and '49260701083' not in s
compile(s,'authenticate_in_memory.py','exec')
output=ROOT/'publication/authenticate_in_memory.py';output.write_text(s)
report={'status':'PARAMETER_ONLY_TRANSPORT_PREPARED_NOT_EXECUTED','baseline_sha256':hashlib.sha256(raw).hexdigest(),'pins':pins,
 'wrapper':{'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(s.encode())).encode()+b'\0'+s.encode()).hexdigest()},
 'reader_sha256':reader_sha,'native_gate_changed':False,'artifact_download_performed':False}
(ROOT/'publication/transport-preparation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
