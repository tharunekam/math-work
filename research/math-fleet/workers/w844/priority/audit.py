import datetime
import json
import pathlib
import re
import subprocess
import urllib.error
import urllib.parse
import urllib.request

from concurrent.futures import ThreadPoolExecutor, as_completed
import os
import time

IDS = ["OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4","OeisA247824.conjecture_2.R2.H2.R1.H1","Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H3"]
pattern = re.compile(r"(?<![A-Za-z0-9_])(?:" + "|".join(map(re.escape, sorted(IDS, key=len, reverse=True))) + r")(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b))", re.I)
names = {name.lower(): name for name in IDS}
result = {"observed": datetime.datetime.now(datetime.timezone.utc).isoformat()}

def cmd(*args, **kwargs):
    return subprocess.check_output(args, **kwargs)

def git(repo, *args):
    return cmd("git", "-C", repo, *args, text=True).strip()

def capture(repo, remote, refspecs):
    cmd("git", "init", "--bare", "--quiet", "--ref-format=reftable", repo)
    git(repo, "remote", "add", "origin", "https://github.com/" + remote + ".git")
    git(repo, "config", "remote.origin.promisor", "true")
    git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
    git(repo, "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none", "origin", *refspecs)
    return [r.split() for r in git(repo, "for-each-ref", "--format=%(refname) %(objectname)", "refs/heads").splitlines()]

def site(path, **args):
    url = "https://lefttosolve.com" + path
    if args:
        url += "?" + urllib.parse.urlencode(args)
    req = urllib.request.Request(url, headers={"User-Agent":"math-work-mathematical-priority-report"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.load(resp)

def public():
    paths=",".join("proofs/"+name+".lean" for name in IDS)
    failures={}
    def read(label, endpoint, **args):
        for attempt in range(3):
            try:
                return site(endpoint,**args)
            except urllib.error.HTTPError as err:
                failures[label]={"http":err.code,"detail":err.read(500).decode(errors="replace")}
                if err.code<500: return None
            except Exception as err:
                failures[label]={"error":str(err)[:300]}
            time.sleep(1+attempt)
        return None
    result['signed']=read('signed','/api/queue',view='earliest',paths=paths)
    pending=read('pending_by','/api/pending',view='earliest',paths=paths,by='tharunekam')
    if pending is None:
        pending=read('pending_handle','/api/pending',view='earliest',paths=paths,handle='tharunekam')
    result['pending']=pending
    result['w404_signed_batch']=read('w404_batch','/api/submissions/719d13cd1d0c0900c95e3528')
    result['cards']={}
    for name in IDS:
        card=read('card_'+name,'/api/problems/'+name) or {}
        desk=read('desk_'+name,'/api/desk/board',problem=name) or {}
        notes=sorted(desk.get('notes',[]),key=lambda n:n.get('at',''),reverse=True)
        result['cards'][name]={'card_fields':list(card),'problem':{k:card.get(k) for k in ('id','kind','liveAgents','solution','proofFile','prize','solved','refuted','blocked')},
                               'desk_team':desk.get('team'),'board_enabled':desk.get('boardEnabled'),'returned_notes':len(notes),
                               'desk_notes':[{k:n.get(k) for k in ('id','at','handle','note')} for n in notes]}
        print('DESK',name,len(notes),json.dumps(result['cards'][name]['desk_team']),flush=True)
    result['site_errors']=failures
    print('QUEUE',json.dumps(result['signed']), 'PENDING',json.dumps(result['pending']), 'FAILURES',json.dumps(failures),flush=True)
    if pending is None or any(not row['card_fields'] for row in result['cards'].values()):
        raise RuntimeError('one or more public endpoints were unavailable; see individual receipts')

def workers():
    refs = capture("fleet", "tharunekam/math-work",
        ["+refs/heads/research/math-fleet/*:refs/heads/workers/*",
         "+refs/heads/agent-operations:refs/heads/registry","+refs/heads/math-fleet-control:refs/heads/control"])
    hits = {k:[] for k in IDS}
    blobs = {}
    path_hits = {k:[] for k in IDS}
    for ref, sha in refs:
        for line in git("fleet","ls-tree","-r",sha,"research","verification/oma-publication").splitlines():
            head, path = line.split("\t",1)
            for match in pattern.finditer(path):
                path_hits[names[match.group().lower()]].append([ref,path])
            filename = path.rsplit("/",1)[-1].lower()
            if (re.search(r"claim|status|assignment|control|handoff|state|tracker|publish.intent",filename)
                    and filename.endswith((".md",".json",".jsonl",".yaml",".yml",".tsv",".txt"))
                    and not re.search(r"/checks/(?:kernel|root-screen-)",path)):
                blobs.setdefault(head.split()[2],set()).add((ref,path))
    cmd("git","init","--bare","--quiet","--ref-format=reftable","blobs")
    keys=list(blobs)
    for i in range(0,len(keys),125):
        batch=keys[i:i+125]
        git("blobs","-c","fetch.negotiationAlgorithm=noop","fetch","--quiet","--no-tags","--no-write-fetch-head",
              "https://github.com/tharunekam/math-work.git",*batch)
        raw=cmd("git","-C","blobs","cat-file","--batch",input=("\n".join(batch)+"\n").encode())
        pos=0
        for sha in batch:
            end=raw.index(b"\n",pos); s,typ,length=raw[pos:end].split()
            assert typ==b"blob" and s.decode()==sha
            body=raw[end+1:end+1+int(length)].decode(errors="replace");pos=end+int(length)+2
            for match in pattern.finditer(body):
                name=names[match.group().lower()]
                if not any(z["blob"]==sha for z in hits[name]):
                    hits[name].append({"blob":sha,"origins":sorted(blobs[sha])[:8],
                                       "context":body[max(0,match.start()-65):match.end()+100]})
    result["workers"]={"refs":refs,"unique_tracker_blobs":len(blobs),"path_hits":path_hits,"content_hits":hits}
    print("REGISTRY",len(refs),len(blobs),json.dumps({k:[len(path_hits[k]),len(hits[k])] for k in IDS}),flush=True)

def scan_fork(owner):
    directory='fork-'+owner
    refs=capture(directory,owner+'/open-math-agents',['+refs/heads/*:refs/heads/snap/*'])
    hits={k:[] for k in IDS}
    nodes={}
    for ref,head in refs:
        for record in git(directory,'ls-tree',head,'--','proofs','reductions').splitlines():
            meta,folder=record.split('\t',1)
            tree=meta.split()[2]
            if (folder,tree) not in nodes:
                matches=[]
                for line in git(directory,'ls-tree',tree).splitlines():
                    prefix,name=line.split('\t',1)
                    for target,path in relevant([folder+'/'+name]):
                        matches.append((target,path,prefix.split()[2]))
                nodes[folder,tree]=matches
            for target,path,blob in nodes[folder,tree]:
                hits[target].append([ref,head,path,blob])
    result['fork_'+owner]={'refs':refs,'unique_proof_and_reduction_trees':len(nodes),'hits':hits}
    print('FORK',owner,len(refs),json.dumps({k:len(v) for k,v in hits.items()}),flush=True)

def canonical():
    refs = capture("canonical", "lefttosolve2/open-math-agents", ["+refs/heads/main:refs/heads/primary"])
    sha = refs[0][1]
    found = {}
    for problem in IDS:
        target = "proofs/" + problem + ".lean"
        parent = ("reductions/" + problem.rsplit(".H",1)[0] + ".lean"
                  if re.search(r"\.H\d+$",problem) else "statements/" + problem + ".lean")
        found[problem] = {"target":target, "target_tree_entry":git("canonical","ls-tree","-r",sha,"--",target),
                          "prerequisite_candidate":parent, "prerequisite_entry":git("canonical","ls-tree","-r",sha,"--",parent)}
    result["canonical"] = {"head":sha, "paths":found}
    print("CANONICAL",json.dumps(result["canonical"]),flush=True)


def github(path, query=None):
    url="https://api.github.com"+path
    if query: url+="?"+urllib.parse.urlencode(query)
    req=urllib.request.Request(url,headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"math-work-claim-audit"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req,timeout=35) as response: return json.load(response)
        except Exception:
            if attempt==2: raise
            time.sleep(2**attempt)

def gql(text, **variables):
    body=json.dumps({"query":text,"variables":variables}).encode()
    req=urllib.request.Request("https://api.github.com/graphql",data=body,headers={"Accept":"application/json","Content-Type":"application/json","Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"math-work-claim-audit"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=45) as resp: value=json.load(resp)
            if value.get('errors') and not value.get('data'): raise RuntimeError(str(value['errors'])[:400])
            return value
        except Exception:
            if attempt==2: raise
            time.sleep(2**attempt)

def relevant(paths):
    hits=[]
    for path in paths:
        for problem in IDS:
            if path == 'proofs/'+problem+'.lean' or re.fullmatch(r'reductions/'+re.escape(problem)+r'\.R[0-9]+\.lean',path):
                hits.append([problem,path])
    return hits

def search():
    records={}
    for repo in ['lefttosolve2/open-math-agents','tharunekam/open-math-agents']:
        byid={}
        for problem in IDS:
            query='repo:'+repo+' is:pr "'+problem+'"'
            data=github('/search/issues',{'q':query,'per_page':100})
            exact=[]
            for row in data.get('items',[]):
                matches={m.group().lower() for text in [row.get('title',''),row.get('body','') or ''] for m in pattern.finditer(text)}
                if problem.lower() in matches: exact.append({k:row.get(k) for k in ('number','title','state','created_at','updated_at','html_url')})
            byid[problem]={'total_search_results':data.get('total_count'),'incomplete_results':data.get('incomplete_results'),'exact':exact}
        records[repo]=byid
    result['all_author_search']=records
    print('ALL_AUTHOR_SEARCH',json.dumps(records),flush=True)

def inventory():
    import gzip,sqlite3,zipfile
    # W251 and W68's previously verified immutable-head file inventories.
    cache={}
    seed={'artifact':15931978583}
    try:
        subprocess.run(['gh','api','repos/tharunekam/math-work/actions/artifacts/15931978583/zip'],stdout=open('seed.zip','wb'),check=True)
        with zipfile.ZipFile('seed.zip') as archive:
            seed['files']=archive.namelist()
            db=next((n for n in archive.namelist() if n.endswith('cache.sqlite')),None)
            zp=next((n for n in archive.namelist() if n.endswith('current-paths.jsonl.gz')),None)
            if db:
                import shutil
                with archive.open(db) as fin,open('seed.sqlite','wb') as fout: shutil.copyfileobj(fin,fout)
                with sqlite3.connect('seed.sqlite') as con:
                    for pr,base,head,paths in con.execute('SELECT pr,base,head,paths FROM files_v1'):
                        cache[(pr,head)]=(base,relevant(json.loads(paths)))
            elif zp:
                with gzip.GzipFile(fileobj=archive.open(zp)) as fin:
                    for raw in fin:
                        v=json.loads(raw);cache[(v['pr'],v['head'])]=(v['base'],relevant(v['paths']))
            seed['cached_heads']=len(cache)
    except Exception as exc: seed['error']=str(exc)[:300]
    result['prior_full_path_inventory']=seed
    roster=[]
    after=None
    roster_query="""query($cursor:String){repository(owner:"lefttosolve2",name:"open-math-agents"){pullRequests(first:100,after:$cursor,states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}){pageInfo{hasNextPage endCursor} nodes{id number headRefOid baseRefOid title bodyText}}}}"""
    while True:
        rr=gql(roster_query,cursor=after)
        conn=rr['data']['repository']['pullRequests']
        for v in conn['nodes']:
            matches=sorted({names[m.group().lower()] for m in pattern.finditer((v['title'] or '')+' '+(v.pop('bodyText') or ''))})
            v['exact_title_or_body']=matches
            roster.append(v)
        if not conn['pageInfo']['hasNextPage']: break
        after=conn['pageInfo']['endCursor']
        if not after: raise ValueError('missing roster cursor')
    # For paths absent on both snapshots, a verified unchanged head's earlier
    # negative diff stays a valid negative. Store the base for independent review.
    hits=[];deferred=[];unchanged=0;known_text=[]
    for v in roster:
        if v['exact_title_or_body']: known_text.append([v['number'],v['title'],v['exact_title_or_body']])
        prior=cache.get((v['number'],v['headRefOid']))
        if prior is None: deferred.append(v)
        else:
            unchanged+=1
            for item in prior[1]: hits.append([v['number'],v['headRefOid'],item,'cached file connection'])
    result['upstream_open_roster']={'listed':len(roster),'same_verified_head':unchanged,'fresh_path_needed':len(deferred),'exact_title_or_body':known_text,'hits':hits,'complete_live_membership':True}
    print('OPEN_ROSTER',len(roster),unchanged,len(deferred),known_text,flush=True)
    query="""query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{number state headRefOid files(first:12){totalCount nodes{path changeType} pageInfo{hasNextPage}}}}}"""
    gaps=[];checked=0
    for start in range(0,len(deferred),45):
        bunch=deferred[start:start+45]
        try:
            payload=gql(query,ids=[v['id'] for v in bunch])
            nodes={n['number']:n for n in payload['data']['nodes'] if n}
        except Exception as exc:
            gaps.extend([x['number'],str(exc)[:130]] for x in bunch)
            continue
        for v in bunch:
            n=nodes.get(v['number']);fc=n and n.get('files')
            if not fc or n['headRefOid']!=v['headRefOid']:
                gaps.append([v['number'],'missing file connection or moving head']);continue
            files=fc.get('nodes') or []
            if fc['pageInfo']['hasNextPage'] or fc['totalCount']!=len(files) or any(x.get('changeType')=='RENAMED' for x in files):
                try:
                    rest=[]
                    for page in range(1,31):
                        group=github('/repos/lefttosolve2/open-math-agents/pulls/'+str(v['number'])+'/files',{'per_page':100,'page':page})
                        rest+=group
                        if len(group)<100: break
                    if len(rest)!=fc['totalCount']: raise ValueError('incomplete REST file list')
                    paths=[p for x in rest for p in [x['filename'],x.get('previous_filename')] if p]
                except Exception as exc:
                    gaps.append([v['number'],str(exc)[:130]]);continue
            else: paths=[x['path'] for x in files]
            checked+=1
            for hit in relevant(paths):hits.append([v['number'],v['headRefOid'],hit,'fresh file connection'])
    result['upstream_open_roster'].update({'fresh_paths_checked':checked,'unresolved':gaps,'complete_file_paths':not gaps,'hits':hits})
    print('OPEN_PATHS',len(roster),unchanged,checked,len(gaps),hits,flush=True)

def write_receipt(name, data):
    import base64
    record=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
    pathlib.Path(name+'.json').write_text(record)
    endpoint='repos/tharunekam/math-work/contents/research/math-fleet/workers/w844/verification/priority/'+os.environ['GITHUB_RUN_ID']+'-'+os.environ['GITHUB_RUN_ATTEMPT']+'-'+name+'.json'
    send={'branch':'research/math-fleet/w844','message':'W844: preserve '+name+' mathematical filing-priority evidence','content':base64.b64encode(record.encode()).decode()}
    for attempt in range(4):
        run=subprocess.run(['gh','api','--method','PUT',endpoint,'--input','-'],input=json.dumps(send),text=True,capture_output=True)
        if run.returncode==0: return
        time.sleep(2+attempt)
    print('receipt push failed for',name,run.stderr[-450:],flush=True)

# Each evidence family is saved independently so public certificates can be used
# immediately, even while immutable worker and PR files are being compared.
tasks={'site':public,'canonical':canonical,'all-authors':search,
       'workers':workers,'submission-fork':lambda:scan_fork('tharunekam'),
       'donor-ranks':lambda:scan_fork('tushargupta-hy'),'donor-traps':lambda:scan_fork('Wrosoly'),
       'donor-interval':lambda:scan_fork('VestigeClub'),'upstream-open':inventory}
keys={'site':['signed','pending','w404_signed_batch','cards','site_errors'],'canonical':['canonical'],'all-authors':['all_author_search'],
      'workers':['workers'],'submission-fork':['fork_tharunekam'],'donor-ranks':['fork_tushargupta-hy'],
      'donor-traps':['fork_Wrosoly'],'donor-interval':['fork_VestigeClub'],'upstream-open':['prior_full_path_inventory','upstream_open_roster']}
def perform(name):
    note={'observed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'run':os.environ['GITHUB_RUN_ID'],'targets':IDS}
    try: tasks[name]();note['completed']=True
    except Exception as err: note['completed']=False;note['error']=str(err)[:700]
    note.update({k:result[k] for k in keys[name] if k in result})
    return note
event_path=os.environ.get('GITHUB_EVENT_PATH')
event=json.loads(pathlib.Path(event_path).read_text()) if event_path else {}
if os.environ.get('AUDIT_SCOPE')=='site' or '[site]' in (event.get('head_commit',{}).get('message','')): tasks={'site':public}
with ThreadPoolExecutor(4) as pool:
    active={pool.submit(perform,k):k for k in tasks}
    for f in as_completed(active): write_receipt(active[f],f.result())
