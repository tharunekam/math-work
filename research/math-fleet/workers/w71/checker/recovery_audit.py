import datetime
import json
import os
import pathlib
import re
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request

OUT = pathlib.Path("recovery-audit")
OUT.mkdir(exist_ok=True)
IDS = ["OeisA69191.conjecture_2","Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2","Green14.W_3_17.R1.H1.R1.H4","Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4","Erdos647.erdos_647","Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2","Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1","mse-69180"]
UP = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
WANT = {f"proofs/{i}.lean" for i in IDS} | {"statements/mse-69180.lean"}
treecache = {}

def write(name, obj):
    (OUT / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
def git(*args):
    return subprocess.check_output(["git", "--git-dir=proof-trees.git", *args], text=True)
def api(path):
    request = urllib.request.Request("https://api.github.com/" + path, headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "User-Agent":"open-math-fleet-priority-audit", "Accept":"application/vnd.github+json"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                return json.load(response)
        except urllib.error.HTTPError as exc:
            if exc.code not in (403, 429, 502, 503, 504) or attempt == 3:
                raise
            time.sleep(min(50, max(int(exc.headers.get("Retry-After", "0")), 5*(attempt+1))))
def ls(ref, folder):
    hashes = git("ls-tree",ref,"--",folder).split()
    if not hashes:
        return {}
    key = hashes[2]
    if key not in treecache:
        entries = {}
        for line in git("ls-tree",key).splitlines():
            meta,name = line.split("\t",1)
            entries[name] = meta.split()[2]
        treecache[key] = entries
    return treecache[key]

subprocess.run(["git","init","--bare","proof-trees.git"],check=True)
for remote,repo in [("up",UP),("fork",FORK)]:
    git("remote","add",remote,"https://github.com/"+repo+".git")
    git("config","remote."+remote+".promisor","true")
    git("config","remote."+remote+".partialclonefilter","blob:none")
    scope = "refs/heads/main:refs/remotes/up/main" if remote=="up" else "+refs/heads/*:refs/remotes/fork/*"
    git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none",remote,scope)
base = git("rev-parse","refs/remotes/up/main").strip()
refs = dict(line.split() for line in git("for-each-ref","--format=%(refname) %(objectname)","refs/remotes/fork").splitlines())
write("refs.json",{"upstream":base,"fork":refs})
main = {}
for folder in ["proofs","reductions","statements"]:
    for name,blob in ls(base,folder).items():
        if any(name == i+".lean" or name.startswith(i+".") for i in IDS):
            main[folder+"/"+name] = blob
write("canonical-prefixes.json",main)
closure_inputs={}
for path,blob in main.items():
    if path.startswith("reductions/"):
        source = git("cat-file","blob",blob)
        kids = sorted(set(re.findall(r"(?m)^\s*(?:(?:noncomputable|private|protected)\s+)*(?:def|abbrev|theorem|lemma)\s+(?:\S+\.)?(H[0-9]+)\b",source)))
        closure_inputs[path] = {"sha":blob, "children":kids}
write("canonical-reductions.json",closure_inputs)
forkmatches = {}
for ref,sha in refs.items():
    files = {}
    for f in WANT:
        folder,name = f.split("/")
        blob = ls(sha,folder).get(name)
        if blob:
            files[f] = blob
    if files:
        forkmatches[ref] = {"sha":sha,"files":files}
write("fork-exact.json",forkmatches)
write("fork-complete.json",{"heads_examined":len(refs),"revision":base,"exact_paths":sorted(WANT)})
print("Fork heads complete",len(refs),len(forkmatches),flush=True)
errors = []
numbers = {}
for repo in [UP,FORK]:
    numbers[repo] = {}
    for i in IDS:
        terms = [i] if i!="mse-69180" else [i,"Perkel"]
        for term in terms:
            try:
                query=f'repo:{repo} is:pr "{term}"'
                for page in range(1,11):
                    part=api("search/issues?"+urllib.parse.urlencode({"q":query,"per_page":100,"page":page}))
                    for pr in part["items"]:
                        numbers[repo][pr["number"]] = {"state":pr["state"],"title":pr["title"],"created_at":pr["created_at"],"closed_at":pr["closed_at"],"user":pr["user"]["login"]}
                    if part["incomplete_results"] or part["total_count"]>1000:
                        errors.append({"scope":"search","query":query,"count":part["total_count"],"incomplete":part["incomplete_results"]})
                    if page*100>=min(1000,part["total_count"]):
                        break
                    time.sleep(2.2)
                time.sleep(2.2)
            except Exception as error:
                errors.append({"scope":"search","query":term,"repo":repo,"error":str(error)})
    try:
        for pg in range(1,25):
            new = api(f"repos/{repo}/pulls?state=all&sort=created&direction=desc&per_page=100&page={pg}")
            for pr in new:
                if pr["created_at"]>="2026-12-05T05:28:00Z":
                    numbers[repo][pr["number"]] = {"state":pr["state"],"title":pr["title"],"created_at":pr["created_at"],"closed_at":pr["closed_at"],"user":pr["user"]["login"]}
            if len(new)<100 or new[-1]["created_at"]<"2026-12-05T05:28:00Z":
                break
    except Exception as error:
        errors.append({"scope":"recent-prs","repo":repo,"error":str(error)})
write("matching-prs.json",numbers)
write("partial-errors.json",errors)
for remote,repo in [("up",UP),("fork",FORK)]:
    # Search-relevant and recent PR heads compare exact file existence against an absent canonical main path.
    # The separate changed-file listing removes false positives inherited from a base.
    pullrefs=sorted(n for n,val in numbers[repo].items() if val["state"]=="open" or (val["closed_at"] or "")>="2026-12-04")
    matches={}
    for start in range(0,len(pullrefs),80):
        chunk=pullrefs[start:start+80]
        specs=[f"+refs/pull/{n}/head:refs/pulls/{remote}/{n}" for n in chunk]
        try:
            git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none",remote,*specs)
        except Exception as error:
            errors.append({"scope":"pull-ref-fetch","repo":repo,"nums":chunk,"error":str(error)})
    for n in pullrefs:
        ref=f"refs/pulls/{remote}/{n}"
        try:
            hits={f:ls(ref,f.split("/")[0]).get(f.split("/")[1]) for f in WANT}
            hits={p:s for p,s in hits.items() if s}
            if hits:
                files=[]
                for pg in range(1,31):
                    batch=api(f"repos/{repo}/pulls/{n}/files?per_page=100&page={pg}")
                    files.extend({"path":v["filename"],"status":v["status"],"sha":v["sha"]} for v in batch if v["filename"] in WANT)
                    if len(batch)<100:
                        break
                matches[n]={"head":git("rev-parse",ref).strip(),"contains":hits,"changed":files,"pr":numbers[repo][n]}
        except Exception as error:
            errors.append({"scope":"pull-exact","repo":repo,"n":n,"error":str(error)})
    write(remote+"-exact.json",{"heads_checked":len(pullrefs),"matches":matches})
write("completion.json",{"errors":errors,"utc":datetime.datetime.now(datetime.timezone.utc).isoformat()})
print("Done",len(errors),flush=True)
