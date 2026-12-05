"""Read public filing order without submitting anything; optionally follow the two-item release."""
import argparse, datetime, hashlib, json, time, urllib.parse, urllib.request
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def fetch(path):
    request=urllib.request.Request('https://lefttosolve.com'+path,headers={'User-Agent':'W138-paired-publication-readback'})
    with urllib.request.urlopen(request,timeout=15) as f:return json.load(f)
def scan(m):
    paths=m['reconcile_before_filing'];found={}
    for service in ['queue','pending']:
        q={'view':'earliest','paths':','.join(paths)}
        if service=='pending':q['by']='tharunekam'
        v=fetch('/api/'+service+'?'+urllib.parse.urlencode(q))
        assert isinstance(v['earliest'],dict)
        if service=='queue':assert v['live']
        found[service]=v
    return found
def main(watch):
    target=ROOT/'staged';m=json.loads((target/'manifest.json').read_bytes());expected={r['path']:r for r in m['files']}
    for count in range(200 if watch else 1):
        try:
            found=scan(m)
            record={'observed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),**found}
            (target/'latest-public-readback.json').write_text(json.dumps(record,indent=2)+'\n')
            signed=found['queue']['earliest']
            if signed or found['pending']['earliest']:
                details={}
                for path,entry in signed.items():
                    r=fetch('/r/'+str(entry['seq']));words=r['line'].split()
                    exact=(path in expected and words[4:7]==[path,expected[path]['blob'],expected[path]['sha256']])
                    details[path]={'sequence':entry['seq'],'expected_bytes':exact,'receipt':r}
                record['signed_files']=details
                batches={r['receipt']['submission'] for r in details.values()}
                record['batches']={batch:fetch(batch) for batch in batches}
                (target/'signed-or-pr-activity.json').write_text(json.dumps(record,indent=2)+'\n')
                print('FILING OR PRIORITY ACTIVITY',[(k,v['sequence'],v['expected_bytes']) for k,v in details.items()],found['pending']['earliest'],flush=True)
                break
            if not count:print('no prior entry for all',len(m['reconcile_before_filing']),'paths at',record['observed_at'],flush=True)
        except (OSError,KeyError,AssertionError) as err:
            print('read retry',err,flush=True)
            if not watch:raise
        if watch:time.sleep(48)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--watch',action='store_true');main(parser.parse_args().watch)
