"""Read both official priority services for each published fleet intake and compare signed envelopes."""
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

def run():
    prior = json.loads((SOURCE/'signed-intake-65-at-23134bd9.json').read_text())
    old = prior['public_submissions']
    prior_paths = {row['path'] for body in old.values() for row in body['receipts']}
    ready_file='verification/oma-publication/ready.json'
    live_root=ROOT/'live-intake'
    manifest=json.loads((live_root/ready_file).read_text(encoding='utf8'))
    ready_head=subprocess.check_output(['git','-C',str(live_root),'rev-parse','HEAD'],text=True).strip()
    ready_blob=subprocess.check_output(['git','-C',str(live_root),'rev-parse','HEAD:'+ready_file],text=True).strip()
    five = list(json.loads(W116.read_text())['files'])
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
    for group in output['queries']:
        for row in group['response']['earliest'].values():
            if isinstance(row, dict):
                for key in ['submission','submissionId','submission_id']:
                    fid = row.get(key)
                    if isinstance(fid,str) and re.fullmatch('[0-9a-f]{24}',fid):
                        discovered.add(fid)
    for fid in sorted(set(old)|discovered):
        body=get('/api/submissions/'+fid)
        assert body['id']==fid and isinstance(body['receipts'],list)
        if fid in old:
            assert body['handle']==old[fid]['handle'] and body['manifest']==old[fid]['manifest'] and body['signature']==old[fid]['signature']
            old_rows={row['path']:row for row in old[fid]['receipts']}
            assert set(old_rows)=={row['path'] for row in body['receipts']}
            for row in body['receipts']:
                assert all(row[k]==old_rows[row['path']][k] for k in ['seq','gitBlob','sha256','submission','entryHash'])
        output['submissions'][fid]=body
        checkpoint()
    output['complete']=True
    output['finished_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
    focus_rows=[r for record in output['submissions'].values() for r in record['receipts'] if r['path'] in [FOCUS,*five]]
    old_changes=[{'seq':r['seq'],'path':r['path'],'state':r['state'],'landed':r.get('landed')} for fid in old for r in output['submissions'][fid]['receipts'] if any(q['seq']==r['seq'] and (q['state'],q.get('landed'))!=(r['state'],r.get('landed')) for q in old[fid]['receipts'])]
    summary={'paths':len(paths),'batches':len(output['queries']),'old_envelopes':len(old),'new_envelopes':sorted(discovered-set(old)),'rows_changed':old_changes,'focus_rows':focus_rows}
    output['summary']=summary
    checkpoint()
    print('LIVE_RECEIPT',json.dumps(summary),flush=True)

if __name__ == '__main__':
    run()
