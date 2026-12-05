"""Refresh ordinary Erdos 107 titles and all recent batches beside the full W116 census."""
import ast
import concurrent.futures
import re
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
def git_helpers():
    source = ROOT / 'baseline/research/math-fleet/workers/w245/publication/check_census.py'
    names = {'cli','fetch','tree_rows','fill_objects'}
    keep=[node for node in ast.parse(source.read_text(encoding='utf8')).body
          if isinstance(node,ast.FunctionDef) and node.name in names]
    assert {n.name for n in keep} == names
    ns={'re':re,'subprocess':subprocess}
    exec(compile(ast.Module(body=keep,type_ignores=[]),str(source),'exec'),ns)
    return ns['cli'],ns['fill_objects']
def check_versions(todo):
    if not todo:
        return {}
    cli,fill=git_helpers()
    repo=OUT/'objects.git'
    if not (repo/'HEAD').is_file():
        cli('git','init','--bare',str(repo))
        cli('git','-C',str(repo),'remote','add','upstream','https://github.com/'+REPO+'.git')
    wanted=['refs/pull/%d/head'%n for n in sorted(todo)]+['refs/heads/main']
    args=['git','ls-remote','https://github.com/'+REPO+'.git',*wanted]
    def snapshot():
        advertised={ref:oid for oid,ref in (line.split() for line in cli(*args,timeout=180).decode().splitlines())}
        result={ref:advertised[ref] for ref in wanted if ref in advertised}
        missing=[ref for ref in wanted if ref not in result]
        def resolve(ref):
            if ref=='refs/heads/main':
                row=api('repos/'+REPO+'/git/ref/heads/main')
                return ref,row['object']['sha']
            number=int(ref.split('/')[2])
            row=api('repos/'+REPO+'/pulls/'+str(number))
            assert row['number']==number and row['base']['repo']['full_name']==REPO
            return ref,row['head']['sha']
        if missing:
            print('FILE_HEAD_IDENTITIES',len(wanted),len(missing),'exact single-PR metadata fallbacks',flush=True)
            with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
                result.update(pool.map(resolve,missing))
        assert set(result)==set(wanted) and all(re.fullmatch(r'[0-9a-f]{40}',h) for h in result.values())
        return result
    refs=snapshot()
    found={}
    paths=sorted(WATCH|set(PACKET['prerequisites']))
    for _ in range(3):
        needed=set(refs.values())-set(found)
        if needed:
            found.update(fill(repo,'upstream',needed,paths))
        fresh=snapshot()
        if refs==fresh:
            break
        refs=fresh
    else:
        raise ValueError('branch heads changed during all three reads')
    main=found[refs['refs/heads/main']]
    assert not WATCH.intersection(main)
    assert all(main.get(p)==v for p,v in PACKET['prerequisite_blobs'].items())
    return {n:dict(head=refs['refs/pull/%d/head'%n],method='git-head-tree',
                   paths=sorted(WATCH.intersection(found[refs['refs/pull/%d/head'%n]])),
                   checked_main=refs['refs/heads/main']) for n in todo}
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
