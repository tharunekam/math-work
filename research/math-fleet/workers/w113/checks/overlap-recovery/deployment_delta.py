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
import tempfile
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


PLAN_FILES = "a8e9ec2b05174dc1a58927717bcbb1d5bd3cb68891aa8f1173027874e9af4b8d"
PLAN_BATCHES = "ec46bf20729a7b456327e5d8852f3487e3c748ef438c5065506654cb72e271d6"


def registered_plan(directory):
    files=(directory/"files.json").read_bytes()
    batches=(directory/"batches.json").read_bytes()
    if hashlib.sha256(files).hexdigest()!=PLAN_FILES or hashlib.sha256(batches).hexdigest()!=PLAN_BATCHES:
        raise ValueError("Release inventory differs from the registered W113 submission plan")
    expected=json.loads(files)
    batches=json.loads(batches)
    if len(expected)!=654 or {p for batch in batches for p in batch["paths"]}!=expected.keys():
        raise ValueError("The signed plan does not cover its release files")
    return expected,["refs/heads/"+batch["branch"] for batch in batches]


def deployment_refs(repository,refs):
    if not SAFE_REPO.fullmatch(repository) or any(not ref.startswith("refs/heads/") or
        any(c not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789/._-" for c in ref) for ref in refs):
        raise ValueError("Invalid signed deployment reference")
    result={ref:None for ref in refs}
    raw=subprocess.check_output(["git","ls-remote","--refs","https://github.com/"+repository+".git",*sorted(result)],timeout=90)
    for line in raw.decode().splitlines():
        sha,full=line.split()
        if full not in result or result[full] is not None or not SHA.fullmatch(sha):
            raise ValueError("Unexpected Git ref")
        result[full]=sha
    return result


def match_bytes(repository,head,path,blob):
    if not SHA.fullmatch(head) or not SHA.fullmatch(blob) or not SAFE_REPO.fullmatch(repository):
        raise ValueError("Invalid source object")
    url=f"https://raw.githubusercontent.com/{repository}/{head}/"+urllib.parse.quote(path,safe="/.")
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"W113-release-source-comparison"}),timeout=35) as response:
        digest=hashlib.sha256()
        with tempfile.SpooledTemporaryFile(max_size=524288) as body:
            while block:=response.read(262144):
                digest.update(block);body.write(block)
            size=body.tell();body.seek(0)
            object_id=hashlib.sha1(f"blob {size}\0".encode())
            while block:=body.read(262144):object_id.update(block)
    if object_id.hexdigest()!=blob:raise ValueError("Raw file does not match its verified Git tree object")
    return {"source_sha256":digest.hexdigest(),"source_bytes":size}


def describe_matches(rows,expected):
    bodies={}
    for row in rows:
        if not row.get("matches"):continue
        details={}
        for path,blob in row["matches"].items():
            if blob not in bodies:
                errors=[]
                for repo in dict.fromkeys([row.get("repository"),REPO]):
                    if not repo:continue
                    try:
                        bodies[blob]=match_bytes(repo,row["head"],path,blob);break
                    except OSError as e:errors.append(str(e))
                if blob not in bodies:
                    raise ValueError("Matching Git object could not be read: "+blob+" "+str(errors))
            actual=bodies[blob]
            wanted=expected.get(path)
            state="outside registered W113 releases" if wanted is None else (
                "same registered source" if wanted==actual["source_sha256"] else "different source at registered path")
            details[path]={"git_blob":blob,**actual,"registered_sha256":wanted,"comparison":state}
        row["match_details"]=details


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


def check_batched(records,baseline,cache,out,roster_sha):
    checkpoint=out/"deployment-partial-trees.json"
    prior=json.loads(checkpoint.read_bytes()) if checkpoint.exists() else {"roster_sha256":roster_sha,"rows":{}}
    if prior["roster_sha256"]!=roster_sha:
        raise ValueError("Partial source checks belong to another deployment roster")
    by_number={r["pr"]:r for r in records}
    solved={int(k):v for k,v in prior["rows"].items()}
    if any(n not in by_number or row["head"]!=by_number[n]["head"] for n,row in solved.items()):
        raise ValueError("A resumed partial source check has a different registered head")
    merge_cache(cache,solved.values())
    queued=[]
    for record in records:
        n=record["pr"]
        if n in solved:continue
        if record["head"] in baseline:
            solved[n]=checked_head(record,baseline,cache,out)
        else:
            queued.append(record)
    groups=[queued[i:i+24] for i in range(0,len(queued),24)]

    def run(group,known):
        try:
            return inspect_group(REPO,group,known,out)
        except (OSError,ValueError,subprocess.SubprocessError):
            if len(group)==1:
                return [checked_head(group[0],baseline,known,out)]
            cut=len(group)//2
            left=run(group[:cut],known)
            merge_cache(known,left)
            return left+run(group[cut:],known)

    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        pending=set()
        while groups or pending:
            while groups and len(pending)<2:
                pending.add(pool.submit(run,groups.pop(0),dict(cache)))
            done,pending=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
            for finished in done:
                verified=finished.result()
                merge_cache(cache,verified)
                solved.update({r["pr"]:r for r in verified})
                write(checkpoint,{"roster_sha256":roster_sha,"rows":solved})
    return sorted(solved.values(),key=lambda r:r["pr"])


def capture(out):
    source=out/"deployment-roster.json"
    if source.exists():
        roster=json.loads(source.read_bytes())
        if roster["baseline_sha256"]!=BASELINE or roster["since_inclusive"]!=START:
            raise ValueError("Wrong immutable deployment roster")
        return source,roster
    bound=out/"deployment-window.json"
    if not bound.exists():
        write(bound,{"lower_inclusive":START,"upper_inclusive":timestamp(),"baseline_sha256":BASELINE})
    pair=json.loads(bound.read_bytes())
    if pair["lower_inclusive"]!=START or pair["baseline_sha256"]!=BASELINE:
        raise ValueError("Original deployment window differs")
    upper=pair["upper_inclusive"]
    expected,windows=bounded_search(START,upper)
    active,closed,pages=nearest_heads(expected,upper)
    roster={"baseline_sha256":BASELINE,"since_inclusive":START,"bounded_at":upper,"captured_at":timestamp(),
            "search_windows":windows,"expected_at_search":expected,"closed_during_read":closed,"recent_pages":pages,
            "heads":list(active.values())}
    write(source,roster)
    return source,roster


def main(ledger,out,fork_refs,plan_directory,roster_only=False):
    expected_sources,planned_refs=registered_plan(plan_directory)
    out.mkdir(exist_ok=True,parents=True)
    sealed=out/"deployment-delta.json"
    if sealed.exists():
        result=json.loads(sealed.read_bytes())
        if not (result["baseline_sha256"]==BASELINE and result["registered_source_inventory_sha256"]==PLAN_FILES
            and result["compressed_ledger_sha256"]==hashlib.sha256((out/"deployment-delta-heads.jsonl.xz").read_bytes()).hexdigest()
            and result["roster_sha256"]==hashlib.sha256((out/"deployment-roster.json").read_bytes()).hexdigest()
            and result["additional_fork_refs"]==sorted(set(fork_refs))):
            raise ValueError("Existing deployment receipt differs from its sealed inputs")
        return result
    b=ledger.read_bytes()
    if hashlib.sha256(b).hexdigest()!=BASELINE:raise ValueError("Wrong frozen census")
    old=[json.loads(line) for line in lzma.decompress(b).splitlines()]
    first={r["pr"]:r for r in old}
    baseline={r["head"]:r for r in old}
    if len(first)!=6208:raise ValueError("Frozen census is incomplete")
    cache={};merge_cache(cache,old)
    if len(cache)!=7788:raise ValueError("Incorrect original directory tree cache")
    source,roster=capture(out)
    roster_sha=hashlib.sha256(source.read_bytes()).hexdigest()
    if roster_only:
        return {"captured":True,"lower_inclusive":START,"upper_inclusive":roster["bounded_at"],
                "numbered_heads":len(roster["heads"]),"sha256":roster_sha}
    reference_sets={REPO:["refs/heads/main"],FORK:list(dict.fromkeys(["refs/heads/main",*planned_refs,*fork_refs]))}
    initial_refs={}
    for repo,refs in reference_sets.items():
        for ref,head in deployment_refs(repo,refs).items():
            if head is None:
                initial_refs[repo,ref]={"repository":repo,"ref":ref,"status":"reference absent"}
                continue
            v=checked_head({"repository":repo,"ref":ref,"head":head},baseline,cache,out)
            merge_cache(cache,[v]);initial_refs[repo,ref]=v
    rows=check_batched(roster["heads"],baseline,cache,out,roster_sha)
    assert {r["pr"] for r in rows}=={r["pr"] for r in roster["heads"]}
    deployed=[]
    for repo,refs in reference_sets.items():
        for ref,head in deployment_refs(repo,refs).items():
            before=initial_refs[repo,ref]
            if head==before.get("head"):
                deployed.append(before)
            elif head:
                refreshed=checked_head({"repository":repo,"ref":ref,"head":head},baseline,cache,out)
                merge_cache(cache,[refreshed])
                refreshed["prior_observed_head"]=before.get("head")
                deployed.append(refreshed)
            else:
                deployed.append({"repository":repo,"ref":ref,"status":"reference absent","prior_observed_head":before.get("head")})
    describe_matches(rows+deployed,expected_sources)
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
             "registered_expected_source_count":len(expected_sources),"registered_source_inventory_sha256":PLAN_FILES,
             "signed_batch_plan_sha256":PLAN_BATCHES,"additional_fork_refs":sorted(set(fork_refs)),"counts":counters,"matches":{str(r["pr"]):r["match_details"] for r in rows if r["matches"]},
             "reference_results":deployed,"roster_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
             "compressed_ledger_sha256":hashlib.sha256(packet).hexdigest(),"late_updates_included":sum(r["updated"]>roster["bounded_at"] for r in rows),
             "recent_list_only":sum(r["pr"] not in searched_numbers for r in rows),
             "closed_during_read":sorted(map(int,roster["closed_during_read"]))}
    write(sealed,results)
    return results

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline","out"):ap.add_argument(arg,type=Path)
    ap.add_argument("--roster-only",action="store_true",help="Freeze the single deployment roster before archiving it and resuming its source checks.")
    ap.add_argument("--plan-dir",type=Path,default=Path(__file__).resolve().parents[2]/"release/final/full-plan")
    ap.add_argument("--fork-ref",action="append",default=[],help="Actual signed submission ref, e.g. refs/heads/oma/... .")
    c=ap.parse_args()
    print(json.dumps(main(c.baseline,c.out,c.fork_ref,c.plan_dir,c.roster_only),sort_keys=True))
