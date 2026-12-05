"""Collect exact bytes and original upstream receipts for existing priority submissions."""
import base64
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

evidence, checkout = map(Path,sys.argv[1:3])
def git(*args):
    return subprocess.check_output(["git","-C",str(checkout),*args])
def document(name):
    return json.loads((evidence / name).read_text())
priority = document("live-closure-and-priorities.json")
items = priority["priority_open_accepted"]
cases = {x["pr"]:x for x in document("maintainer-existing-27-accepted-proofs.json")["pull_requests"]}
shards = {x["pr"]:x for x in document("seven-upstream-shard-verdicts-47477129528.json")}
old = {x["number"]:x for x in document("confirmed-open-authored-47473730104.json")["pull_requests"]}
base = git("rev-parse","HEAD").decode().strip()
assert base == priority["canonical_main"]
refs = ["+refs/pull/%d/head:refs/pack/pr-%d" % (x["pr"],x["pr"]) for x in items]
git("fetch","--depth=1","--no-tags","--filter=blob:none","origin",*refs)
members = {}
records = []
for x in items:
    pr, target, head = x["pr"], x["target"], x["head"]
    ref = "refs/pack/pr-" + str(pr)
    assert git("rev-parse",ref).decode().strip() == head
    path = "proofs/" + target + ".lean"
    blob = git("rev-parse",ref+":"+path).decode().strip()
    assert blob == next(f["head_blob"] for f in old[pr]["files"] if f["path"]==path)
    source = git("show",ref+":"+path)
    source_hash = hashlib.sha256(source).hexdigest()
    source_bytes = len(source)
    prefix = "pr-"+str(pr)+"/"
    prerequisite = "reductions/"+target.rsplit(".",1)[0]+".lean" if re.search(r"[.]H[1-4]$",target) else "statements/"+target+".lean"
    at_head = git("rev-parse",ref+":"+prerequisite).decode().strip()
    at_base = git("rev-parse",base+":"+prerequisite).decode().strip()
    parentsource = git("show",base+":"+prerequisite)
    proof_present = subprocess.run(["git","-C",str(checkout),"cat-file","-e",base+":"+path],capture_output=True).returncode == 0
    if pr in shards:
        historical=shards[pr]
        assert historical["head"]==head and any(y["verdict"]=="accepted" and y["head"]==head and y["polarity"]==x["polarity"] for y in historical["records"])
    else:
        historical=cases[pr]
        assert historical["submitted_head"]==head and historical["verdict"]=="accepted" and historical["source"]["sha256"]==source_hash
    members[prefix+path]=source
    members[prefix+prerequisite]=parentsource
    members[prefix+"original-upstream-verdict.json"]=(json.dumps(historical,sort_keys=True,indent=2)+"\n").encode()
    records.append({**x,"source_path":path,"source_blob":blob,"source_bytes":source_bytes,"source_sha256":source_hash,
                    "canonical_path_present":proof_present,"prerequisite":prerequisite,"prerequisite_at_head":at_head,
                    "prerequisite_at_main":at_base,"prerequisite_sha256":hashlib.sha256(parentsource).hexdigest(),"prerequisite_unchanged":at_head==at_base,
                    "public_solved_entry_at_snapshot":False,"local_member_prefix":prefix})
manifest={"canonical_main":base,"site_index_sha256":priority["original_site_reply_sha256"],"scope":"Exact source, canonical prerequisite, and original authenticated upstream acceptance for five already open PRs. Preserve their existing identities and credit. Current merge authority is separate.","records":records}
summary=(json.dumps(manifest,sort_keys=True,indent=2)+"\n").encode()
members["manifest.json"]=summary
with tarfile.open("previous-five-accepted.tar.xz","w:xz",preset=9) as tar:
    for name,data in sorted(members.items()):
        info=tarfile.TarInfo(name)
        info.mtime=0
        info.mode=0o644
        info.size=len(data)
        tar.addfile(info,io.BytesIO(data))
Path("previous-five-accepted.json").write_bytes(summary)
for prefix, data in [("W40_FIVE_INDEX",summary),("W40_FIVE_ARCHIVE",Path("previous-five-accepted.tar.xz").read_bytes())]:
    for i in range(0,len(data),7500):
        print(prefix+"_%03d=" % (i//7500)+base64.b64encode(data[i:i+7500]).decode())
    print(prefix+"_SHA256="+hashlib.sha256(data).hexdigest())
