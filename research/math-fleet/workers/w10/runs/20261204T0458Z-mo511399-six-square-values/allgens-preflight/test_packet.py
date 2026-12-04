"""Offline finite-model and immutable-source controls for the hosted packet."""
from pathlib import Path
from unittest.mock import patch
import hashlib,io,json,os,sys,tempfile
ROOT=Path(__file__).resolve().parent;packet=ROOT.parent/'allgens-ci';sys.path.insert(0,str(packet))
from run_bins import process
raw=b'21000 z 1 [0,161,0,4160,16900] 2 [2,2] [0:130:1] [130:2340:1] [-5:0:1] [-26:0:1]\n'
class Response(io.BytesIO):
    status=200;headers={'Content-Length':str(len(raw))}
    def geturl(self):return 'https://raw.githubusercontent.com/JohnCremona/ecdata/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens/allgens.20000-29999'
blob=hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest();row={'start':20000,'file':'allgens/allgens.20000-29999','git_blob':blob};assertions=[]
with tempfile.TemporaryDirectory() as d:
    tmp=Path(d);out=tmp/'out.json'
    with patch.dict(os.environ,{'GITHUB_SHA':'local-fixture','GITHUB_RUN_ID':'fixture','GITHUB_RUN_ATTEMPT':'1'}),patch('urllib.request.urlopen',return_value=Response(raw)) as opener:process(row,out,tmp)
    j=json.loads(out.read_text());assert opener.call_count==1;assertions.append('one mocked immutable GET; no live network')
    assert j['counts']['full_torsion_rank_eligible']==1 and j['counts']['point_occurrences']==363;assertions.append('one two-generator input and 363 finite rational coordinate occurrences')
    assert j['counts']['cliques']==15 and j['complete_for_bounded_search'] and not j['counts']['capped'];assertions.append('15 four-coordinate cliques, no omitted large gcd, bounded complete status')
    assert j['content_sha256']==hashlib.sha256(raw).hexdigest() and j['git_blob']==blob;assertions.append('input SHA-256 and Git blob SHA-1 independently match')
    expected=[{'coeffs':[1,5,26],'x':[1,4,24,97,17480760],'square_roots':[18,105,1375,10962,833320674911]}];assert j['found']==expected;assertions.append('known five positive inputs and all five square roots recovered exactly')
    try:
        with patch('urllib.request.urlopen',return_value=Response(raw)),patch('run_bins.emit',side_effect=AssertionError('parser unexpectedly called')) as parser:process({**row,'git_blob':'0'*40},tmp/'bad',tmp)
    except ValueError as exc:assert str(exc)=='Git blob identity differs from pinned manifest' and not parser.called;failure=str(exc)
    else:raise AssertionError('bad blob accepted')
    assert not (tmp/'bad').exists();assertions.append('mismatched expected Git blob rejected before parser; no positive output file')
    manifest=json.loads((packet/'inputs.json').read_text());assert [r['start'] for r in manifest['remaining']]==list(range(20000,500000,10000));assert len(manifest['completed_locally'])==2;assertions.append('24 disjoint two-bin shards cover the remaining 48 sources; completed two pilot bins excluded')
    for line in (packet/'CODE.SHA256').read_text().splitlines():
        digest,name=line.split();assert hashlib.sha256((packet/name).read_bytes()).hexdigest()==digest
    assertions.append('each CODE.SHA256 entry independently verified')
    files={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in packet.iterdir() if p.is_file()}
    receipt={'classification':'offline mocked source preflight; no live hosted result or proof of MO511399','fixture_bytes':raw.decode(),'fixture_sha256':hashlib.sha256(raw).hexdigest(),'fixture_git_blob':blob,'assertions':assertions,'positive':expected,'negative_message':failure,'packet_sha256':files}
    (ROOT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print('offline fixture assertions passed',len(assertions))
