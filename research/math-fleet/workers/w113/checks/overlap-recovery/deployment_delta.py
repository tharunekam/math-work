"""Check changed and new upstream submissions once against the frozen 6,208-head W113 audit."""
import argparse
import concurrent.futures
import datetime as dt
import hashlib
import json
import lzma
import os
from pathlib import Path
import subprocess
import time
import urllib.parse
import urllib.request

from complete_coverage import REPO, SAFE_REPO, SHA, inspect_group, merge_cache, write

FORK = "tharunekam/open-math-agents"
BASELINE = "cde25407bd41bd74f41224deae5d53094e5fe44be7fdc65f41dd961cafd20e75"
START = "2026-12-05T10:43:00Z"  # Inclusive start of the frozen census's final update window.


def timestamp():
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def read_api(path, query):
    url = "https://api.github.com/" + path + "?" + urllib.parse.urlencode(query)
    headers = {"Accept":"application/vnd.github+json","User-Agent":"W113-regional-release",
               "X-GitHub-Api-Version":"2022-11-28"}
    if os.environ.get("GH_TOKEN"):
        headers["Authorization"]="Bearer "+os.environ["GH_TOKEN"]
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=45) as response:
                return json.load(response)
        except OSError as error:
            if attempt==2 or getattr(error,"code",None) in (403,429):
                raise
            time.sleep(2**attempt)


def bounded_search(low,high,read=read_api):
    """Enumerate a bounded issue-search interval, splitting only at the 1,000-result cap."""
    formula=f"repo:{REPO} is:pr is:open updated:{low}..{high}"
    def page(number):
        result=read("search/issues",{"q":formula,"per_page":100,"page":number,"sort":"updated","order":"asc"})
        if result["incomplete_results"]:
            raise ValueError("GitHub marked the bounded search incomplete")
        return result
    first=page(1)
    if first["total_count"]>1000:
        lo,hi=map(lambda z:dt.datetime.fromisoformat(z.replace("Z","+00:00")),(low,high))
        seconds=int((hi-lo).total_seconds())
        if seconds<=0:
            raise ValueError("More than 1,000 updates in a single second")
        half=lo+dt.timedelta(seconds=seconds//2)
        encode=lambda t:t.strftime("%Y-%m-%dT%H:%M:%SZ")
        left,windows1=bounded_search(low,encode(half),read)
        right,windows2=bounded_search(encode(half+dt.timedelta(seconds=1)),high,read)
        if left.keys()&right.keys():
            raise ValueError("PR membership changed between bounded search windows")
        return {**left,**right},windows1+windows2
    items=list(first["items"])
    pages=(first["total_count"]+99)//100
    for p in range(2,pages+1):
        r=page(p)
        if r["total_count"]!=first["total_count"]:
            raise ValueError("Open submission membership changed during pagination")
        items.extend(r["items"])
    out={r["number"]:r["updated_at"] for r in items}
    if len(out)!=len(items) or len(items)!=first["total_count"] or any(not low<=v<=high for v in out.values()):
        raise ValueError("The bounded open-submission roster could not be reconciled")
    return out,[{"low":low,"high":high,"count":len(out),"pages":max(1,pages)}]


def decode_pull(r):
    head=r["head"]
    if r["base"]["repo"]["full_name"]!=REPO or not SHA.fullmatch(head["sha"]):
        raise ValueError("The numbered PR supplied an unrelated source repository or commit")
    fork=(head.get("repo") or {}).get("full_name")
    if fork and not SAFE_REPO.fullmatch(fork):
        raise ValueError("Invalid contributor repository")
    return {"pr":r["number"],"state":r["state"],"head":head["sha"],"repository":fork,
            "ref":head["ref"],"updated":r["updated_at"]}


def nearest_heads(expected, upper, read=read_api):
    """Read all matching head identities from recent pull pages, including concurrently newer tips."""
    active={}
    recent={}
    page=1
    while True:
        rows=read("repos/"+REPO+"/pulls",{"state":"open","sort":"updated","direction":"desc","per_page":100,"page":page})
        if not rows:
            break
        for item in rows:
            row=decode_pull(item)
            if row["updated"]<START:
                continue
            if row["pr"] in expected:
                active.setdefault(row["pr"],row)
            else:
                recent.setdefault(row["pr"],row)
        if min(i["updated_at"] for i in rows)<START or len(rows)<100:break
        page+=1
    closed={}
    for n in sorted(expected.keys()-active.keys()):
        row=decode_pull(read(f"repos/{REPO}/pulls/{n}",{}))
        if row["pr"]!=n:
            raise ValueError("Wrong fallback pull request")
        if row["state"]=="open":active[n]=row
        else:closed[n]=row
    return {**active,**recent},closed,page


def tip(repository,ref):
    if not SAFE_REPO.fullmatch(repository) or not ref.startswith("refs/heads/"):
        raise ValueError("Invalid signed deployment reference")
    out=subprocess.check_output(["git","ls-remote","--refs","https://github.com/"+repository+".git",ref],timeout=90).decode().splitlines()
    if not out:
        return None
    sha,full=out[0].split()
    if len(out)!=1 or full!=ref or not SHA.fullmatch(sha):raise ValueError("Mismatched Git ref")
    return sha


def checked_head(record, baseline, cache, scratch):
    head=record["head"]
    if head in baseline:
        prior=baseline[head]
        return {**record,"dirs":prior["dirs"],"matches":prior["matches"],"cached_commit":True}
    for repository in dict.fromkeys([REPO,record.get("repository")]):
        if not repository:continue
        try:
            return inspect_group(repository,[record],cache,scratch)[0]
        except (OSError,ValueError,subprocess.SubprocessError):
            if repository==record.get("repository"):raise
    raise ValueError("Could not resolve the registered Git head "+head)


def check_batched(records,baseline,cache,out):
    solved=[]
    queued=[]
    for r in records:
        if r["head"] in baseline:solved.append(checked_head(r,baseline,cache,out))
        else:queued.append(r)
    groups=[queued[i:i+24] for i in range(0,len(queued),24)]
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        def run(group):
            try:return inspect_group(REPO,group,dict(cache),out)
            except (OSError,ValueError,subprocess.SubprocessError):
                if len(group)==1:return [checked_head(group[0],baseline,cache,out)]
                k=len(group)//2
                return run(group[:k])+run(group[k:])
        for group in pool.map(run,groups):solved.extend(group)
    merge_cache(cache,solved)
    return sorted(solved,key=lambda r:r["pr"])


def main(ledger,out,fork_refs):
    out.mkdir(exist_ok=True,parents=True)
    sealed=out/"deployment-delta.json"
    if sealed.exists():
        raise ValueError("This single deployment pass already produced its report")
    b=ledger.read_bytes()
    if hashlib.sha256(b).hexdigest()!=BASELINE:raise ValueError("Wrong frozen census")
    old=[json.loads(line) for line in lzma.decompress(b).splitlines()]
    first={r["pr"]:r for r in old}
    baseline={r["head"]:r for r in old}
    if len(first)!=6208:raise ValueError("Frozen census is incomplete")
    cache={};merge_cache(cache,old)
    if len(cache)!=7788:raise ValueError("Incorrect original directory tree cache")
    source=out/"deployment-roster.json"
    if source.exists():
        roster=json.loads(source.read_bytes())
    else:
        upper=timestamp()
        expected,windows=bounded_search(START,upper)
        active,closed,pages=nearest_heads(expected,upper)
        roster={"baseline_sha256":BASELINE,"since_inclusive":START,"bounded_at":upper,"captured_at":timestamp(),
                "search_windows":windows,"expected_at_search":expected,"closed_during_read":closed,"recent_pages":pages,
                "heads":list(active.values())}
        write(source,roster)
    if roster["baseline_sha256"]!=BASELINE or roster["since_inclusive"]!=START:raise ValueError("Wrong prior roster")
    deployed=[]
    for repo,ref in [(REPO,"refs/heads/main"),(FORK,"refs/heads/main")]+[(FORK,r) for r in fork_refs]:
        h=tip(repo,ref)
        if h is None:
            deployed.append({"repository":repo,"ref":ref,"status":"reference absent"});continue
        r=checked_head({"repository":repo,"ref":ref,"head":h},baseline,cache,out)
        merge_cache(cache,[r]);deployed.append(r)
    rows=check_batched(roster["heads"],baseline,cache,out)
    assert {r["pr"] for r in rows}=={r["pr"] for r in roster["heads"]}
    initial_deployment=deployed
    deployed=[]
    for before in initial_deployment:
        repo,ref=before["repository"],before["ref"]
        current=tip(repo,ref)
        if current==before.get("head"):
            deployed.append(before)
        elif current:
            refreshed=checked_head({"repository":repo,"ref":ref,"head":current},baseline,cache,out)
            merge_cache(cache,[refreshed])
            refreshed["prior_observed_head"]=before.get("head")
            deployed.append(refreshed)
        else:
            deployed.append({"repository":repo,"ref":ref,"status":"reference absent","prior_observed_head":before.get("head")})
    for r in rows:
        oldrow=first.get(r["pr"])
        r["frozen_comparison"]=("new" if oldrow is None else "unchanged" if oldrow["head"]==r["head"] else "changed")
    data=b"".join((json.dumps(r,sort_keys=True,separators=(",",":"))+"\n").encode() for r in rows)
    packet=lzma.compress(data,preset=6)
    (out/"deployment-delta-heads.jsonl.xz").write_bytes(packet)
    counters={k:sum(r["frozen_comparison"]==k for r in rows) for k in ("new","changed","unchanged")}
    searched_numbers={int(k) for k in roster["expected_at_search"]}
    results={"baseline_sha256":BASELINE,"baseline_count":6208,"prior_directory_trees":7788,"all_verified_directory_trees":len(cache),
             "lower_inclusive":START,"upper_inclusive":roster["bounded_at"],"finished":timestamp(),"numbers_inspected":len(rows),
             "counts":counters,"matches":{str(r["pr"]):r["matches"] for r in rows if r["matches"]},
             "reference_results":deployed,"roster_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
             "compressed_ledger_sha256":hashlib.sha256(packet).hexdigest(),"late_updates_included":sum(r["updated"]>roster["bounded_at"] for r in rows),
             "recent_list_only":sum(r["pr"] not in searched_numbers for r in rows),
             "closed_during_read":sorted(map(int,roster["closed_during_read"]))}
    write(sealed,results)
    return results

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline","out"):ap.add_argument(arg,type=Path)
    ap.add_argument("--fork-ref",action="append",default=[],help="Actual signed submission ref, e.g. refs/heads/oma/... .")
    c=ap.parse_args()
    print(json.dumps(main(c.baseline,c.out,c.fork_ref),sort_keys=True))
