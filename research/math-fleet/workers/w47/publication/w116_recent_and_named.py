"""Refresh ordinary Erdos 107 titles and all recent batches beside the full W116 census."""
import collections
import datetime as dt
import json
import os
from pathlib import Path
import subprocess
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from urllib.error import HTTPError

ROOT = Path.cwd()
PACKET = json.loads((ROOT / 'release/research/math-fleet/workers/w116/delivery/READY_FOR_PUBLISH.json').read_text())
WATCH = set(PACKET['exclusion_paths'])
REPO = "lefttosolve2/open-math-agents"
T0 = "2026-12-05T22:04:00Z"
OUT = Path('w116-extra')
OUT.mkdir(exist_ok=True)
HEADERS = {'User-Agent':'OMA-W116-release-freshness', 'Authorization':'Bearer ' + os.environ['GH_TOKEN'],
           'Accept':'application/vnd.github+json'}
def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()
def api(path, data=None):
    address = 'https://api.github.com/' + path
    for i in range(4):
        try:
            req = Request(address, headers=HEADERS, data=None if data is None else json.dumps(data).encode())
            with urlopen(req, timeout=35) as response:
                return json.load(response)
        except HTTPError as e:
            if e.code not in (429,500,502,503,504) or i == 3:
                raise
            time.sleep(max(int(e.headers.get('Retry-After', 0)), 5*(i+1)))
def search(q):
    found = {}
    for page in range(1,11):
        result = api('search/issues?' + urlencode(dict(q='repo:'+REPO+' is:pr is:open base:main ' + q,
                                                     per_page=100, page=page)))
        if result['incomplete_results']:
            raise ValueError('search index incomplete: '+q)
        assert result['total_count'] <= 1000
        for item in result['items']:
            found[item['number']] = item['title']
        if len(result['items']) < 100:
            assert len(found) == result['total_count']
            return found
    raise ValueError('search count above protocol bound')
def signed():
    value = {}
    for path, extra in [('queue',{}),('pending',{'by':'tharunekam'})]:
        prefix = 'https://lefttosolve.com/api/'+path+'?'
        req = Request(prefix + urlencode(dict(view='earliest',paths=','.join(sorted(WATCH)),**extra)),
                      headers={'User-Agent':'OMA-W116-release-freshness'})
        with urlopen(req,timeout=30) as response:
            data = json.load(response)
        assert isinstance(data['earliest'],dict)
        if path == 'queue':
            assert data['live'] is True
        value[path]=data
    return value
def graphql(ids):
    selector = 'state baseRefOid headRefOid changedFiles files(first:100){totalCount pageInfo{hasNextPage} nodes{path changeType}}'
    query = '{repository(owner:"lefttosolve2",name:"open-math-agents"){'+ ' '.join('p%d:pullRequest(number:%d){%s}'%(n,n,selector) for n in ids) + '}}'
    raw = api('graphql', {'query':query})
    assert 'errors' not in raw,raw.get('errors')
    return {int(k[1:]):v for k,v in raw['data']['repository'].items()}
def full_compare(p):
    c=api('repos/'+REPO+'/compare/'+p['baseRefOid']+'...'+p['headRefOid'])
    rows=c['files']
    if len(rows)>0:
        assert len(rows)==p['changedFiles'] and len(rows)<300
    else:
        mb,h=c['merge_base_commit']['sha'],p['headRefOid']
        if mb != h:
            roots=[api('repos/'+REPO+'/git/commits/'+k)['tree']['sha'] for k in [mb,h]]
            assert roots[0]==roots[1], (mb,h,roots)
        assert p['changedFiles']==0
    return sorted({x[key] for x in rows for key in ('filename','previous_filename') if key in x})
def check_versions(todo):
    versions={}
    ids=sorted(todo)
    for j in range(0,len(ids),8):
        chunk=graphql(ids[j:j+8])
        for n,p in chunk.items():
            if p['state']!='OPEN':
                versions[n]=p['state']
                continue
            conn=p['files']
            nodes=conn['nodes']
            count=p['changedFiles']
            if count>0 and count==conn['totalCount']==len(nodes) and not conn['pageInfo']['hasNextPage'] and all(x['changeType']!='RENAMED' for x in nodes):
                paths=sorted(x['path'] for x in nodes)
                method='terminal-graphql-files'
            else:
                paths=full_compare(p)
                method='rest-comparison-and-empty-git-trees'
            versions[n]=dict(base=p['baseRefOid'],head=p['headRefOid'],path_count=count,paths=paths,method=method)
    return versions
def main():
    observations = {'began':now(), 'versioned_census_run':47568848990,'cutoff':T0,'complete':False}
    try:
        aggregate = {}
        ids = {}
        queries=['in:title "Erdős 107"','in:title "Erdos 107"','in:title Erdos107','in:title "[batch]" updated:>='+T0]
        observations['membership_queries']={}
        for q in queries:
            group=search(q)
            observations['membership_queries'][q]=len(group)
            ids.update(group)
        aggregate.update(check_versions(ids))
        refresh=search('in:title "[batch]" updated:>='+observations['began'][:19]+'Z')
        aggregate.update(check_versions(refresh))
        observations['versions']=aggregate
        hits=[{'pr':n,'path':x} for n,row in aggregate.items() if isinstance(row,dict) for x in set(row['paths']) & WATCH]
        site=signed()
        observations.update(complete=True,sites=site,hits=hits,observed_versions=len(aggregate),
                            clear=not hits and not any(x['earliest'] for x in site.values()))
        print('SUPPLEMENTAL_TERMINAL',json.dumps({k:v for k,v in observations.items() if k!='versions'}))
    finally:
        observations['finished']=now()
        (OUT/'receipt.json').write_text(json.dumps(observations,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()
