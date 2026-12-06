"""Read both official priority services for each published fleet intake and compare signed envelopes."""
import base64
import hashlib
import tempfile
import datetime
import json
from pathlib import Path
import re
import subprocess
import time
import urllib.parse
import urllib.request

ROOT = Path.cwd()
SOURCE = ROOT / 'record/verification/oma-publication/reconciliation/2026-12-05'
FOCUS = 'proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean'
W116 = ROOT / 'research/math-fleet/workers/w47/publication/w116-final-handoff/READY_FOR_PUBLISH.json'

def get(path, **query):
    url = 'https://lefttosolve.com' + path
    if query:
        url += '?' + urllib.parse.urlencode(query)
    request = urllib.request.Request(url, headers={'Accept': 'application/json', 'User-Agent': 'math-work-release-reconciliation/1'})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(request, timeout=25) as response:
                assert response.status == 200, response.status
                data = json.load(response)
                assert isinstance(data, dict)
                return data
        except (OSError, ValueError) as error:
            print('Public read', path, type(error).__name__, str(error), flush=True)
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def authenticate_owner(batch, prior):
    key = prior['public_signing_key']
    fingerprint = 'SHA256:' + base64.b64encode(hashlib.sha256(base64.b64decode(key.split()[1], validate=True)).digest()).decode().rstrip('=')
    assert fingerprint == prior['ssh_key_fingerprint'] == 'SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc'
    assert batch['handle'] == 'tharunekam' and batch['accepted'] == len(batch['receipts'])
    with tempfile.TemporaryDirectory() as directory:
        signers = Path(directory)/'allowed'
        sigfile = Path(directory)/'signature'
        signers.write_text('tharunekam '+key+'\n')
        sigfile.write_text(batch['signature'])
        subprocess.run(['ssh-keygen','-Y','verify','-f',str(signers),'-I','tharunekam','-n','lefttosolve-submit','-s',str(sigfile)],input=batch['manifest'].encode(),check=True,stdout=subprocess.DEVNULL)
    sig = base64.b64decode(''.join(s for s in batch['signature'].splitlines() if not s.startswith('-----')),validate=True)
    digest = hashlib.sha256(sig).hexdigest()
    previous = None
    for row in batch['receipts']:
        assert row['submission'] == batch['id'] and row['handle'] == batch['handle'] and row['sigDigest'] == digest
        line = ' '.join(str(v) for v in ('r1',row['seq'],row['receivedAt'],row['handle'],row['path'],row['gitBlob'],row['sha256'],batch['id'],digest,row['prevHash']))
        assert hashlib.sha256(line.encode()).hexdigest() == row['entryHash']
        if previous and previous['seq'] + 1 == row['seq']:
            assert previous['entryHash'] == row['prevHash']
        assert ' '.join(['file',row['path'],row['gitBlob'],row['sha256']]) in batch['manifest'].splitlines()
        previous = row

def run():
    prior = json.loads((SOURCE/'signed-intake-65-at-23134bd9.json').read_text())
    old = prior['public_submissions']
    prior_paths = {row['path'] for body in old.values() for row in body['receipts']}
    ready_file='verification/oma-publication/ready.json'
    live_root=ROOT/'live-intake'
    manifest=json.loads((live_root/ready_file).read_text(encoding='utf8'))
    ready_head=subprocess.check_output(['git','-C',str(live_root),'rev-parse','HEAD'],text=True).strip()
    ready_blob=subprocess.check_output(['git','-C',str(live_root),'rev-parse','HEAD:'+ready_file],text=True).strip()
    w116_packet = json.loads(W116.read_text())
    five = list(w116_packet['files'])
    paths = [FOCUS,*five,*sorted(({x['path'] for x in manifest['files']} | prior_paths) - {FOCUS,*five})]
    assert len(set(paths)) == len(paths)
    output = {'ready_head':ready_head,'ready_blob':ready_blob,'ready_files':len(manifest['files']),'read_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'focus':FOCUS,'queries':[],'submissions':{}}
    receipts = ROOT/'fleet-signed-live.json'
    def checkpoint():
        receipts.write_text(json.dumps(output,indent=2)+'\n',encoding='utf8')
    for i in range(0,len(paths),12):
        group = paths[i:i+12]
        for api in ['queue','pending']:
            opts = {'view':'earliest','paths':','.join(group)}
            if api == 'pending':
                opts['by']='tharunekam'
            body=get('/api/'+api,**opts)
            rows = body.get('earliest')
            assert isinstance(rows, dict)
            if api == 'queue':
                assert body.get('live') is True
                assert not (set(rows)-set(group))
            else:
                assert all(any(key==p or key.lower()==Path(p).stem.lower() for p in group) for key in rows)
            output['queries'].append({'api':api,'paths':group,'response':body})
            checkpoint()
            if i == 0:
                print('PRIORITY_FOCUS',api,json.dumps(rows),flush=True)
    discovered = set()
    links = {}
    known = {r['seq'] for batch in old.values() for r in batch['receipts']}
    for group in output['queries']:
        if group['api'] != 'queue':
            continue
        for path, row in group['response']['earliest'].items():
            if row['handle'] != 'tharunekam' or row['seq'] in known:
                continue
            seq = row['seq']
            page = get('/api/receipts', after=seq-2, limit=3)
            rows = page['receipts']
            rec = next(r for r in rows if r['seq']==seq)
            parts = rec['line'].split(' ')
            assert len(parts)==10 and parts[:5]==['r1',str(seq),row['receivedAt'],'tharunekam',path]
            for position, entry in enumerate(rows):
                assert hashlib.sha256(entry['line'].encode()).hexdigest()==entry['entryHash']
                if position:
                    assert entry['seq']==rows[position-1]['seq']+1 and entry['line'].split(' ')[-1]==rows[position-1]['entryHash']
            assert re.fullmatch('[0-9a-f]{24}',parts[7])
            discovered.add(parts[7])
            links[seq]={'path':path,'blob':parts[5],'sha256':parts[6],'batch':parts[7],'entryHash':rec['entryHash']}
            output.setdefault('public_chain_witnesses',{})[str(seq)]=page
            checkpoint()
    for fid in sorted(set(old)|discovered):
        body=get('/api/submissions/'+fid)
        assert body['id']==fid and isinstance(body['receipts'],list)
        authenticate_owner(body,prior)
        if fid in old:
            assert body['handle']==old[fid]['handle'] and body['manifest']==old[fid]['manifest'] and body['signature']==old[fid]['signature']
            old_rows={row['path']:row for row in old[fid]['receipts']}
            assert set(old_rows)=={row['path'] for row in body['receipts']}
            for row in body['receipts']:
                assert all(row[k]==old_rows[row['path']][k] for k in ['seq','gitBlob','sha256','submission','entryHash'])
        output['submissions'][fid]=body
        checkpoint()
    for seq, link in links.items():
        row = next(r for r in output['submissions'][link['batch']]['receipts'] if r['seq']==seq)
        assert [row['path'],row['gitBlob'],row['sha256'],row['entryHash']]==[link['path'],link['blob'],link['sha256'],link['entryHash']]
    expected={x['path']:(x['blob'],x['sha256']) for x in manifest['files']}
    expected.update({path:(r['blob'],r['sha256']) for path,r in w116_packet['files'].items()})
    output['w116_clean_fork_head']=w116_packet['fork_head']
    output['exact_source_matches']={str(seq): expected.get(link['path'])==(link['blob'],link['sha256']) for seq,link in links.items()}
    output['complete']=True
    output['finished_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
    focus_rows=[r for record in output['submissions'].values() for r in record['receipts'] if r['path'] in [FOCUS,*five]]
    old_changes=[{'seq':r['seq'],'path':r['path'],'state':r['state'],'landed':r.get('landed'),'reason':r.get('reason')} for fid in old for r in output['submissions'][fid]['receipts'] if any(q['seq']==r['seq'] and (q['state'],q.get('landed'))!=(r['state'],r.get('landed')) for q in old[fid]['receipts'])]
    summary={'paths':len(paths),'batches':len(output['queries']),'old_envelopes':len(old),'new_envelopes':sorted(discovered-set(old)),'rows_changed':old_changes,'focus_rows':focus_rows}
    for seq,link in sorted(links.items()):
        row=next(r for r in output['submissions'][link['batch']]['receipts'] if r['seq']==seq)
        print('VERIFIED_REGISTERED_ROW',json.dumps({'seq':seq,'path':link['path'],'batch':link['batch'],'sha256':link['sha256'],'state':row['state'],'landed':row.get('landed'),'matches_registered_bytes':output['exact_source_matches'][str(seq)]}),flush=True)
    output['summary']=summary
    checkpoint()
    print('LIVE_RECEIPT',json.dumps(summary),flush=True)

if __name__ == '__main__':
    run()
