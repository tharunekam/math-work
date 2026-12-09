"""Replay the landing registry, earlier-batch holds and publication views at fixed Git tips."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
import json,subprocess,sys
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request,urlopen
from collections import Counter
root=Path(__file__).resolve().parent
repo=root/'w844-physical/objects.git';work=root/'landing-52021/stock.git'
def git(r,*args):return subprocess.check_output(['git','-C',str(r),*args])
stock=git(repo,'rev-parse',sys.argv[1]).decode().strip()
registry=git(work,'rev-parse',sys.argv[2]).decode().strip()
rows=json.loads(git(work,'show',registry+':verification/oma-publication/ready.json'))['files']
holds=json.loads(git(work,'show',registry+':verification/oma-publication/batch-holds.json'))['files']
opens={f['path']:p['number'] for p in json.loads((root/'official26-physical.json').read_bytes())['pulls'] for f in p['files']}
paths=[r['path'] for r in rows];projections={}
for directory in ['proofs','reductions','statements']:
    for raw in git(repo,'ls-tree','-z',stock+':'+directory).split(b'\0'):
        if raw:
            header,name=raw.split(b'\t');projections[directory+'/'+name.decode()]=header.split()[2].decode()
def fetch(args):
    offset,name,by=args
    q={'view':'earliest','paths':','.join(paths[offset:offset+14])}
    if by:q['by']=by
    url='https://lefttosolve.com/api/'+name+'?'+urlencode(q)
    with urlopen(Request(url,headers={'User-Agent':'math-work-verified-publication-index','Accept':'application/json'}),timeout=65) as result:
        data=json.load(result);assert result.status==200 and isinstance(data['earliest'],dict)
    return {'view':by or 'signed','url':url,'data':data,'at':datetime.now(timezone.utc).isoformat()}
with ThreadPoolExecutor(max_workers=4) as e:
    reads=list(e.map(fetch,[(i,n,by) for i in range(0,len(paths),14) for n,by in [('queue',''),('pending','tharunekam'),('pending','longvvy')]]))
views={k:{} for k in ['signed','tharunekam','longvvy']}
for doc in reads:views[doc['view']].update(doc['data']['earliest'])
decisions=[]
for r in rows:
    path=r['path'];canonical=projections.get(path);prereq=r.get('prerequisite_path');parent=projections.get(prereq)
    signed=views['signed'].get(path);pending=views['tharunekam'].get(path) or views['longvvy'].get(path)
    hold=holds.get(path);fleet=opens.get(path)
    if canonical==r['blob']:state='exact canonical landing'
    elif signed:state='signed by owner' if signed['handle']=='tharunekam' else 'earlier signed by other'
    elif hold:state='held by existing batch'
    elif pending or fleet:state='public PR'
    elif canonical:state='existing canonical proof'
    elif prereq and parent and (parent==r.get('prerequisite_blob') or 'prerequisite_blob' not in r):state='canonical prerequisite ready'
    else:state='requires prerequisite review'
    decisions.append(dict(path=path,status=state,canonical=canonical,prerequisite=prereq,actual_parent=parent,expected_parent=r.get('prerequisite_blob'),source_blob=r['blob'],signed=signed,public=pending,earlier_holds=hold,open_fleet_pr=fleet))
out=dict(canonical=stock,registry=registry,at=datetime.now(timezone.utc).isoformat(),counts=Counter(r['status'] for r in decisions),reads=reads,rows=decisions)
(root/sys.argv[3]).write_text(json.dumps(out,indent=2)+'\n')
print(dict(out['counts']),[(r['path'],r['status']) for r in decisions if r['status'] in ('exact canonical landing','canonical prerequisite ready')],flush=True)
