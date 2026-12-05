"""Check all currently open PR final changed-file lists against the selected A247824 paths."""
import concurrent.futures
import datetime
import gzip
import hashlib
import json
import os
import pathlib
import re
import sqlite3
import subprocess
import tempfile
import time
import urllib.parse
import urllib.request
import zipfile

parent=pathlib.Path(__file__).resolve().parent
helpers={}
exec(compile((parent/'audit.py').read_text().split('\ntasks={',1)[0],'audit.py','exec'),helpers)
base='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4'
ids=[base,base+'.R1.H1',base+'.R1.H2','OeisA247824.conjecture_2.R2.H2.R1.H1']
pats={v:re.compile(r'(?<![\w])'+re.escape(v)+r'(?![\w]|\.(?:R\d|H\d))',re.I) for v in ids}
paths={p for v in ids for p in ['proofs/'+v+'.lean'] }
def relevant(seq):
    return [p for p in seq if p in paths or any(re.fullmatch('reductions/'+re.escape(v)+r'\.R\d+\.lean',p) for v in ids)]
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def post(name,data):
    helpers['write_receipt']('open-'+name,{'at':now(),'run':os.environ['GITHUB_RUN_ID'],**data})
def api(path, query):
    url='https://api.github.com'+path+'?'+urllib.parse.urlencode(query)
    headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json',
             'Accept-Encoding':'gzip','User-Agent':'math-work-file-index'}
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=55) as f:
                data=f.read()
                if f.headers.get('Content-Encoding')=='gzip': data=gzip.decompress(data)
                return json.loads(data)
        except Exception:
            if attempt==2: raise
            time.sleep(2**attempt)
def count():
    val=helpers['gql']('query { repository(owner:"lefttosolve2",name:"open-math-agents"){pullRequests(states:OPEN){totalCount}}}')
    return val['data']['repository']['pullRequests']['totalCount']
def page(n):
    vals=api('/repos/lefttosolve2/open-math-agents/pulls',{'state':'open','per_page':100,'sort':'created','direction':'asc','page':n})
    return [(v['number'],v['node_id'],v['head']['sha'],v['base']['sha'],
             [k for k,r in pats.items() if r.search((v['title'] or '')+' '+(v['body'] or ''))]) for v in vals]
def check_group(batch):
    gql='query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{number state headRefOid changedFiles files(first:12){totalCount nodes{path changeType} pageInfo{hasNextPage}}}}}'
    nodes=helpers['gql'](gql,ids=[v[1] for v in batch]).get('data',{}).get('nodes') or []
    by_num={v['number']:v for v in nodes if v}
    checked=[]; unresolved=[]; hits=[]; empty=[]
    for num,_,head,_,_ in batch:
        v=by_num.get(num); fc=(v or {}).get('files')
        if not fc or v['headRefOid']!=head:
            unresolved.append([num,'missing response or moving head']);continue
        if fc['totalCount'] != v['changedFiles']:
            unresolved.append([num,'file connection count differs from PR changedFiles']);continue
        fs=fc.get('nodes') or []
        if fc['pageInfo']['hasNextPage'] or fc['totalCount']!=len(fs) or any(t.get('changeType')=='RENAMED' for t in fs):
            rest=[]
            try:
                for i in range(1,31):
                    z=api('/repos/lefttosolve2/open-math-agents/pulls/'+str(num)+'/files',{'page':i,'per_page':100})
                    rest+=z
                    if len(z)<100: break
                if len(rest)!=fc['totalCount']: raise ValueError('incomplete multi-page file list')
            except Exception as e:
                unresolved.append([num,str(e)[:120]]);continue
            names=[p for t in rest for p in (t['filename'],t.get('previous_filename')) if p]
        else: names=[t['path'] for t in fs]
        for p in relevant(names): hits.append([num,head,p])
        if not names: empty.append([num,head])
        checked.append(num)
    return checked,unresolved,hits,empty
def work():
    seed={}
    subprocess.run(['gh','api','repos/tharunekam/math-work/actions/artifacts/15931978583/zip'],stdout=open('seed.zip','wb'),check=True)
    with zipfile.ZipFile('seed.zip') as arc:
        sn=next(n for n in arc.namelist() if n.endswith('cache.sqlite'))
        import shutil
        with arc.open(sn) as src, open('seed.sqlite','wb') as out: shutil.copyfileobj(src,out)
    with sqlite3.connect('seed.sqlite') as db:
        for pr,head,fset in db.execute('select pr,head,paths from files_v1'):
            seq=json.loads(fset)
            if seq: seed[pr,head]=relevant(seq)
    with open('w245.zip','wb') as dest:
        subprocess.run(['gh','api','repos/tharunekam/math-work/actions/artifacts/15947588488/zip'],stdout=dest,check=True)
    assert hashlib.sha256(pathlib.Path('w245.zip').read_bytes()).hexdigest()=='f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28'
    effective={188769:'0d8733661f88d30bdc15bdcc5bcf38c7c94e5caa',189459:'ac71ffb4f6f2bf669ae0cf41eade86ec7a66eea1',194170:'f1f8deeb03185b83afe306d41700c3795fc40135',194238:'b315815ca5692e41ab739c0d153e6d1c559acd3d'}
    w245hits=[]; versions=set(); endpoints=0
    with zipfile.ZipFile('w245.zip') as arc:
        clearance=json.loads(arc.read('clearance.json'))
        assert clearance['terminal_profiles']['gaps']==0
        with arc.open('current-changed-paths.jsonl.gz') as raw,gzip.GzipFile(fileobj=raw) as gz:
            for line in gz:
                row=json.loads(line); pr,head,seq=row['pr'],row['head'],row['paths']
                assert (pr,head) not in versions and len(seq)==len(set(seq))
                if not seq: assert effective.get(pr)==head
                versions.add((pr,head)); endpoints+=len(seq)
                got=relevant(seq); seed[pr,head]=got
                w245hits.extend([pr,head,p] for p in got)
    assert len(versions)==6464 and endpoints==264728
    post('w245',{'archive':15947588488,'nominal_empty_native_resolution':47568533869,
                 'versions':len(versions),'paths':endpoints,'hits':w245hits,
                 'cutoff':clearance['terminal_profiles']['check_end'],'scope':clearance['scope']})
    before=count();rows={}
    pages=list(range(1,(before+99)//100+3))
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        for records in pool.map(page,pages):
            rows.update({v[0]:v for v in records})
    after=count()
    updated=[]
    cutoff=datetime.datetime.fromisoformat(start)
    for i in range(1,30):
        recent=api('/repos/lefttosolve2/open-math-agents/pulls',{'state':'all','per_page':100,'sort':'updated','direction':'desc','page':i})
        older=False
        for v in recent:
            if datetime.datetime.fromisoformat(v['updated_at'].replace('Z','+00:00')) < cutoff: older=True;break
            num=v['number']
            if v['state']=='open':
                rows[num]=(num,v['node_id'],v['head']['sha'],v['base']['sha'],[k for k,r in pats.items() if r.search((v['title'] or '')+' '+(v['body'] or ''))])
            else: rows.pop(num,None)
            updated.append(num)
        if older or len(recent)<100: break
    record={'snapshot_start':start,'count_start':before,'count_after_pages':after,'count_after_refresh':count(),
            'pages':len(pages),'listed':len(rows),'updated_since_start':len(set(updated)),
            'title_or_body':[[n,v[4]] for n,v in rows.items() if v[4]],'seed_nonempty':len(seed)}
    hits=[];todo=[]
    for n,v in rows.items():
        if (n,v[2]) in seed:
            hits.extend([[n,v[2],p] for p in seed[n,v[2]]])
        else: todo.append(v)
    record['cached_matches']=len(rows)-len(todo);record['needs_fresh']=len(todo);record['hits']=hits
    post('roster',record)
    with gzip.open('roster.json.gz','wt') as gz: json.dump(list(rows.values()),gz,separators=(',',':'))
    groups=[todo[i:i+65] for i in range(0,len(todo),65)]
    checked=0; gaps=[]; empty=[]; completed=0; verified_since_save=[]
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        futures={pool.submit(check_group,g):g for g in groups}
        for f in concurrent.futures.as_completed(futures):
            group=futures[f]
            try:
                good,unknown,found,zero=f.result()
                checked+=len(good);gaps+=unknown;hits+=found;empty+=zero
                heads = {row[0]:row[2] for row in group}
                verified_since_save.extend(str(number)+" "+heads[number] for number in good)
            except Exception as e:
                gaps+=[[v[0],str(e)[:120]] for v in group]
            completed+=1
            if completed%100==0:
                post('progress-'+str(completed),{'groups':completed,'count':checked,'missing':len(gaps),'hits':hits,
                     'target_ids':ids,'verified_pr_heads_since_previous_checkpoint':verified_since_save})
                verified_since_save=[]
    record.update({'target_ids':ids,'verified_pr_heads_since_previous_checkpoint':verified_since_save,'fresh_checked':checked,'unresolved':gaps,'empty_file_connections':len(empty),'hits':hits,
                   'finished':now(),'complete_for_listed':not gaps and checked+record['cached_matches']==len(rows)})
    with gzip.open('empty.json.gz','wt') as gz: json.dump(empty,gz)
    post('final',record)
start=now()
with tempfile.TemporaryDirectory() as td:
    os.chdir(td)
    work()
