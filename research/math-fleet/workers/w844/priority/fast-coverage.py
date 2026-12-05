"""Refresh all-author membership and resolve every current batch PR changed-file list."""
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
import urllib.error
import urllib.parse
import urllib.request
import zipfile

parent=pathlib.Path(__file__).resolve().parent
helpers={}
exec(compile((parent/'audit.py').read_text().split('\ntasks={',1)[0],'audit.py','exec'),helpers)
base='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4'
finite="Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
ids=[base,base+'.R1.H1',base+'.R1.H2','OeisA247824.conjecture_2.R2.H2.R1.H1',finite]
ids.extend(finite+'.R1.H'+str(index) for index in range(1,5))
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
def check_one_group(batch):
    gql='query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{number state headRefOid changedFiles files(first:12){totalCount nodes{path changeType} pageInfo{hasNextPage}}}}}'
    nodes=helpers['gql'](gql,ids=[v[1] for v in batch]).get('data',{}).get('nodes') or []
    by_num={v['number']:v for v in nodes if v}
    checked=[]; unresolved=[]; hits=[]; empty=[]
    for num,_,head,_,_,_ in batch:
        v=by_num.get(num); fc=(v or {}).get('files')
        if not fc or v['headRefOid']!=head:
            unresolved.append([num,'missing response or moving head']);continue
        if fc['totalCount'] != v['changedFiles']:
            unresolved.append([num,'file count disagrees with changedFiles'])
            continue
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
        checked.append([num,head,names])
    return checked,unresolved,hits,empty

def check_group(batch):
    try:
        return check_one_group(batch)
    except (urllib.error.URLError, TimeoutError) as error:
        if isinstance(error, urllib.error.HTTPError) and error.code in (403,429):
            raise
        if len(batch)==1:
            raise
        midpoint=len(batch)//2
        first=check_group(batch[:midpoint])
        second=check_group(batch[midpoint:])
        return tuple(left+right for left,right in zip(first,second))

def refresh_rows(rows, cutoff):
    updated=set()
    pages=0
    for attempt in range(3):
        page_number=1
        while True:
            recent=api("/repos/lefttosolve2/open-math-agents/pulls",
                       {"state":"all","per_page":100,"sort":"updated","direction":"desc","page":page_number})
            pages+=1
            older=False
            for item in recent:
                changed_at=datetime.datetime.fromisoformat(item["updated_at"].replace("Z","+00:00"))
                if changed_at<cutoff:
                    older=True
                    break
                number=item["number"]
                if item["state"]=="open":
                    title=item["title"] or ""
                    text=title+" "+(item["body"] or "")
                    rows[number]=(number,item["node_id"],item["head"]["sha"],item["base"]["sha"],
                                  [key for key,pattern in pats.items() if pattern.search(text)],title)
                else:
                    rows.pop(number,None)
                updated.add(number)
            if older or len(recent)<100:
                break
            page_number+=1
        current=count()
        if current==len(rows):
            return current,pages,len(updated)
    return current,pages,len(updated)

def final_context():
    observed=now()
    w404="Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H3"
    all_ids=ids+[w404]
    exact_paths=sorted({"proofs/"+target+".lean" for target in all_ids} |
                       {"reductions/"+base+".R1.lean","reductions/"+finite+".R1.lean"})
    parents={
        base:"reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.lean",
        finite:"reductions/"+finite.rsplit(".H",1)[0]+".lean",
        ids[3]:"reductions/"+ids[3].rsplit(".H",1)[0]+".lean",
        w404:"reductions/"+w404.rsplit(".H",1)[0]+".lean",
    }
    helpers["IDS"]=all_ids
    helpers["names"]={value.lower():value for value in all_ids}
    helpers["pattern"]=re.compile(r"(?<![A-Za-z0-9_])(?:"+
        "|".join(map(re.escape,sorted(all_ids,key=len,reverse=True)))+
        r")(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b))",re.I)
    data=helpers["result"]
    result={"observed":observed,"exact_paths":exact_paths,"errors":{}}
    def live():
        asks={
            "signed_all":("/api/queue",{"view":"earliest","paths":",".join(exact_paths)}),
            "signed_other":("/api/queue",{"view":"earliest","paths":",".join(exact_paths),"by":"tharunekam"}),
            "pending_all":("/api/pending",{"view":"earliest","paths":",".join(exact_paths)}),
            "pending_other":("/api/pending",{"view":"earliest","paths":",".join(exact_paths),"by":"tharunekam"}),
            "w404_batch":("/api/submissions/719d13cd1d0c0900c95e3528",{}),
        }
        values={}
        def read(item):
            endpoint,params=item
            for attempt in range(3):
                try:
                    return helpers["site"](endpoint,**params)
                except Exception:
                    if attempt==2:
                        raise
                    time.sleep(1+attempt)
        with concurrent.futures.ThreadPoolExecutor(5) as pool:
            futures={pool.submit(read,item):key for key,item in asks.items()}
            for future in concurrent.futures.as_completed(futures):
                key=futures[future]
                try:
                    values[key]=future.result()
                except Exception as error:
                    result["errors"][key]=str(error)[:500]
        return values
    def main():
        refs=helpers["capture"]("final-canonical","lefttosolve2/open-math-agents",
                                ["+refs/heads/main:refs/heads/primary"])
        head=refs[0][1]
        entries={path:helpers["git"]("final-canonical","ls-tree","-r",head,"--",path)
                 for path in sorted(set(exact_paths)|set(parents.values()))}
        catalog=json.loads(helpers["git"]("final-canonical","show",head+":data/catalog.json"))
        catalog_blob=helpers["git"]("final-canonical","rev-parse",head+":data/catalog.json")
        return {"head":head,"entries":entries,"parent_paths":parents,
                "catalog_meta":catalog.get("meta"),"catalog_blob":catalog_blob}
    def fork():
        helpers["scan_fork"]("tharunekam")
        return data["fork_tharunekam"]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        futures={pool.submit(action):key for key,action in
                 (("live",live),("canonical",main),("fork",fork))}
        for future in concurrent.futures.as_completed(futures):
            key=futures[future]
            try:
                result[key]=future.result()
            except Exception as error:
                result["errors"][key]=str(error)[:500]
    supersession=os.environ.get("W844_SUPERSESSION")
    if supersession and pathlib.Path(supersession).exists():
        result["supersession"]=json.loads(pathlib.Path(supersession).read_text())
    result["finished"]=now()
    post("final-live",result)
    return result


def work():
    # This source completed every membership page. Its file inventory was partial.
    roster_archive=15954588831
    roster_digest="51db9f0f401edf17ca7f9fcfdddc8fe270444545c91752c52e7b8576768581ba"
    with open("seed.zip","wb") as destination:
        subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{roster_archive}/zip"],
                       stdout=destination,check=True)
    assert hashlib.sha256(pathlib.Path("seed.zip").read_bytes()).hexdigest()==roster_digest
    seed={}
    rows={}
    with zipfile.ZipFile("seed.zip") as archive:
        def member(name):
            return next(path for path in archive.namelist() if path.endswith(name))
        summary=json.loads(archive.read(member("summary.json")))
        assert summary["membership_scan_finished"] and summary["listed"]==45457
        with archive.open(member("current-roster.jsonl.gz")) as raw, gzip.GzipFile(fileobj=raw) as compressed:
            for line in compressed:
                row=json.loads(line)
                if row["state"]!="OPEN":
                    continue
                number=row["number"]
                title=row["title"] or ""
                rows[number]=(number,row["id"],row["headRefOid"],row["baseRefOid"],
                              [key for key,pattern in pats.items() if pattern.search(title)],title)
        with archive.open(member("current-paths.jsonl.gz")) as raw, gzip.GzipFile(fileobj=raw) as compressed:
            for line in compressed:
                row=json.loads(line)
                if row["paths"]:
                    seed[row["pr"],row["head"]]=relevant(row["paths"])
    before=count()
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

    # Include every update from before the first original membership request.
    cutoff=datetime.datetime.fromisoformat("2026-12-05T19:00:00+00:00")
    current_count,refresh_pages,updated_count=refresh_rows(rows,cutoff)
    batches={number:row for number,row in rows.items() if re.search(r"\[batch\]",row[5],re.I)}
    record={
        "scope":"All current open [batch] PR changed paths, with a complete refreshed all-author title roster",
        "runner":{"image":os.environ.get("ImageOS"),"architecture":os.environ.get("RUNNER_ARCH"),
                  "selected_label":"windows-2025"},
        "target_ids":ids,"snapshot_start":start,
        "roster_source":{"run":47545327565,"artifact":roster_archive,"sha256":roster_digest,
                         "membership_started_before":"2026-12-05T19:17:16+00:00"},
        "refresh_from":cutoff.isoformat(),"count_start":before,"count_after_refresh":current_count,
        "listed":len(rows),"batch_listed":len(batches),"refresh_pages":refresh_pages,
        "membership_matches_count":current_count==len(rows),
        "updated_since_source":updated_count,"title_and_recent_body_matches":[[n,v[4]] for n,v in rows.items() if v[4]],
        "ordinary_pr_target_index":"The official /api/pending earliest-path index determines ordinary-PR targets.",
        "seed_versions":len(seed),
    }
    hits=[]
    todo=[]
    for number,row in batches.items():
        if (number,row[2]) in seed:
            hits.extend([number,row[2],path] for path in seed[number,row[2]])
        else:
            todo.append(row)
    record["cached_matches"]=len(batches)-len(todo)
    record["needs_fresh"]=len(todo)
    record["hits"]=hits
    post("roster",record)
    groups=[todo[index:index+65] for index in range(0,len(todo),65)]
    checked=0
    gaps=[]
    empty=[]
    completed=0
    fresh_paths=[]
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        futures={pool.submit(check_group,group):group for group in groups}
        for future in concurrent.futures.as_completed(futures):
            group=futures[future]
            try:
                good,unknown,found,zero=future.result()
                checked+=len(good)
                fresh_paths.extend(good)
                for number,head,names in good:
                    seed[number,head]=relevant(names)
                gaps.extend(unknown)
                hits.extend(found)
                empty.extend(zero)
            except Exception as error:
                gaps.extend([row[0],str(error)[:200]] for row in group)
            completed+=1
            if completed%10==0:
                post("progress-"+str(completed),{
                    "scope":record["scope"],"target_ids":ids,"groups":completed,
                    "checked":checked,"unresolved":gaps,"hits":hits,
                    "new_immutable_file_maps_since_previous_checkpoint":fresh_paths,
                })
                fresh_paths=[]

    context=final_context()
    refreshed_count,delta_pages,delta_updates=refresh_rows(
        rows,datetime.datetime.fromisoformat(start))
    final_batches={number:row for number,row in rows.items()
                   if re.search(r"\[batch\]",row[5],re.I)}
    delta=[row for row in final_batches.values() if (row[0],row[2]) not in seed]
    delta_groups=[delta[index:index+65] for index in range(0,len(delta),65)]
    delta_errors=[]
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        futures={pool.submit(check_group,group):group for group in delta_groups}
        for future in concurrent.futures.as_completed(futures):
            group=futures[future]
            try:
                good,unknown,found,zero=future.result()
                fresh_paths.extend(good)
                empty.extend(zero)
                delta_errors.extend(unknown)
                for number,head,names in good:
                    seed[number,head]=relevant(names)
            except Exception as error:
                delta_errors.extend([row[0],str(error)[:200]] for row in group)
    unresolved=[[number,row[2]] for number,row in final_batches.items()
                if (number,row[2]) not in seed]
    final_hits=[[number,row[2],path] for number,row in final_batches.items()
                for path in seed.get((number,row[2]),[])]
    record.update({
        "initial_fresh_checked":checked,"initial_unresolved":gaps,
        "empty_file_connections":empty,"finished":now(),
        "initial_listed":record["listed"],"initial_batch_listed":record["batch_listed"],
        "listed":len(rows),"batch_listed":len(final_batches),
        "count_after_refresh":refreshed_count,
        "membership_matches_count":refreshed_count==len(rows),
        "final_delta_pages":delta_pages,"final_delta_updated":delta_updates,
        "final_delta_needed_files":len(delta),"final_delta_errors":delta_errors,
        "unresolved":unresolved,"hits":final_hits,
        "new_immutable_file_maps_since_previous_checkpoint":fresh_paths,
        "title_and_recent_body_matches":[[n,v[4]] for n,v in rows.items() if v[4]],
        "complete_batch_paths":not unresolved,
        "final_context":context,
    })
    post("final",record)

start=now()
with tempfile.TemporaryDirectory() as directory:
    os.chdir(directory)
    work()
