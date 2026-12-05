"""Verify the site's hash-chained signed ledger and bind interested intake paths."""
from pathlib import Path
from datetime import datetime,timezone
from urllib.request import Request,urlopen
import hashlib,json,time

here=Path(__file__).resolve().parent
rows=json.loads((here/'NEW-INTAKE-23.json').read_bytes());items={r['path']:r for r in rows}
save=here/'NEW-INTAKE-LEDGER.json'
result=json.loads(save.read_bytes()) if save.exists() else {'seq':0,'chain':'','matches':[],'recent_owner_submissions':[]}
def page(after):
    url='https://lefttosolve.com/api/receipts?after='+str(after)+'&limit=1000&t='+str(int(time.time()))
    for i in range(4):
        try:return json.load(urlopen(Request(url,headers={'User-Agent':'Open-Math-Research'}),timeout=25))
        except (OSError,ValueError):
            if i==3:raise
            time.sleep(min(8,2**i))
def checkpoint():
    tmp=save.with_suffix('.tmp');tmp.write_text(json.dumps(result,indent=2)+'\n');tmp.replace(save)
while True:
    data=page(result['seq'])
    if result['seq']==0 and data['receipts']:
        first=data['receipts'][0];result['genesis_previous_hash']=first['line'].split(' ')[-1]
        result['chain']=result['genesis_previous_hash']
    for row in data['receipts']:
        line=row['line'];s=line.split(' ');assert row['seq']==result['seq']+1 and s[-1]==result['chain']
        hashed=hashlib.sha256(line.encode()).hexdigest();assert hashed==row['entryHash']
        if s[4] in items:
            r=items[s[4]]
            result['matches'].append({'seq':row['seq'],'received_at':s[2],'handle':s[3],'path':s[4],
                                      'blob':s[5],'sha256':s[6],'submission':s[7],
                                      'matches_intake_bytes':r['blob']==s[5] and r['sha256']==s[6]})
        if s[3]=='tharunekam' and s[2]>'2026-12-05T12:00:00Z':
            if s[7] not in [x['id'] for x in result['recent_owner_submissions']]:
                result['recent_owner_submissions'].append({'seq':row['seq'],'id':s[7],'at':s[2]})
        result['seq']=row['seq'];result['chain']=hashed
    result['as_of']=datetime.now(timezone.utc).isoformat()
    checkpoint()
    if result['seq']==data['head']['seq']:
        assert result['chain']==data['head']['hash'];break
    if not data['receipts']:raise ValueError('missing advertised page')
print('verified',result['seq'],'matches',len(result['matches']),'recent owner sends',result['recent_owner_submissions'],flush=True)
for m in result['matches']:
    print(m['seq'],m['handle'],m['path'],m['matches_intake_bytes'],flush=True)
