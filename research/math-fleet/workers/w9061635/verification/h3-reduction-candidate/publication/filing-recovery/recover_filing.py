"""Resume the complete H3 filename audit from authenticated native metadata pages."""
from pathlib import Path
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
import re
import signal
import subprocess
import time
import urllib.request

ROOT = Path.cwd()
SOURCE = ROOT / "source"
EVIDENCE = ROOT / "evidence"
BASE = Path("research/math-fleet/workers/w9061635/verification/h3-reduction-candidate/publication")
BASELINE = BASE / "filing-audits/48316628790"
BASELINE_TREE = "d755ff3e6ccf8e5491ff091c7336ba72ede2a9e3"
RECOVERY = BASE / "filing-recovery"
OUT = ROOT / "recovery-results"
OUT.mkdir(exist_ok=True)
TARGET = "oeis-a059958.R1.H2.R1.H3"
BASELINE_START = "2026-12-09T14:11:27Z"
BUDGET = int(os.environ.get("AUDIT_BUDGET_SECONDS", "600"))
BATCH = 1500
STARTED = time.monotonic()

def now():
    return datetime.now(timezone.utc).isoformat()

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")

def git(directory, *arguments, data=None, timeout=180):
    process = subprocess.Popen(["git", *arguments], cwd=directory, stdin=subprocess.PIPE,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    try:
        stdout, stderr = process.communicate(data, timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        stdout, stderr = process.communicate()
        save("git-timeout.json", {"arguments": arguments, "native_exit": None,
            "termination_exit": process.returncode, "timeout_seconds": timeout})
        (OUT / "git-timeout.stdout").write_bytes(stdout)
        (OUT / "git-timeout.stderr").write_bytes(stderr)
        raise RuntimeError("bounded Git operation timed out")
    if process.returncode:
        (OUT / "git-last-failure.stderr").write_bytes(stderr)
        raise RuntimeError(str(arguments)+" "+stderr.decode("utf-8", errors="replace")[-2000:])
    return stdout

def api(path, label):
    request = urllib.request.Request("https://api.github.com/repos/lefttosolve2/open-math-agents/"+path,
        headers={"Accept": "application/vnd.github+json", "Authorization": "Bearer "+os.environ["GH_TOKEN"],
                 "User-Agent": "Wilson-H3-cached-filing-recovery"})
    with urllib.request.urlopen(request, timeout=45) as response:
        raw = response.read()
    (OUT / (label+".json.gz")).write_bytes(gzip.compress(raw, mtime=0))
    return json.loads(raw)

def row_of(item):
    return {"number": item["number"], "head": item["head"]["sha"], "title": item["title"],
            "body": item.get("body") or "", "head_ref": item["head"]["ref"],
            "url": item["html_url"], "updated_at": item["updated_at"]}

def refresh(pulls, label, deadline):
    page = 1
    while time.monotonic() < deadline:
        rows = api("pulls?state=open&sort=updated&direction=desc&per_page=100&page="+str(page),
                   label+"-"+str(page))
        assert isinstance(rows, list)
        for item in rows:
            if item["updated_at"] >= BASELINE_START:
                pulls[item["number"]] = row_of(item)
        if len(rows) < 100 or any(item["updated_at"] < BASELINE_START for item in rows):
            return {"pages": page, "read_utc": now(), "complete": True}
        page += 1
    return {"pages": page-1, "read_utc": now(), "complete": False,
            "reason": "bounded native metadata refresh time expired"}

def checkpoint(label):
    relative = RECOVERY / "native" / os.environ["GITHUB_RUN_ID"] / ("attempt-"+os.environ["GITHUB_RUN_ATTEMPT"])
    destination = EVIDENCE / relative
    destination.mkdir(parents=True, exist_ok=True)
    import shutil
    for path in OUT.iterdir():
        if path.is_file():
            shutil.copyfile(path, destination/path.name)
    git(EVIDENCE, "add", "--", relative.as_posix())
    changed = subprocess.run(["git", "diff", "--cached", "--quiet"], cwd=EVIDENCE).returncode
    if changed == 0:
        return
    git(EVIDENCE, "commit", "-m", "A059958 H3 preserve actual filename audit progress "+label)
    for attempt in range(8):
        try:
            git(EVIDENCE, "pull", "--rebase", "--no-tags", "origin", "research/math-fleet/w9061635")
            git(EVIDENCE, "push", "origin", "HEAD:refs/heads/research/math-fleet/w9061635")
            return
        except RuntimeError:
            if attempt == 7:
                raise
            time.sleep(2)

def objects(directory, identifiers, chunk=24):
    unique = list(dict.fromkeys(identifiers))
    for start in range(0,len(unique),chunk):
        wanted = unique[start:start+chunk]
        raw = git(directory,"cat-file","--batch",data=("\n".join(wanted)+"\n").encode(),timeout=120)
        offset = 0
        for expected in wanted:
            separator = raw.index(b"\n",offset)
            header = raw[offset:separator].decode().split()
            if len(header) != 3:
                raise RuntimeError("missing Git object "+repr(header))
            identifier,kind,size = header
            assert identifier == expected
            begin=separator+1
            end=begin+int(size)
            yield identifier,kind,raw[begin:end]
            assert raw[end:end+1] == b"\n"
            offset=end+1
        assert offset == len(raw)

def tree_entries(raw):
    offset=0
    while offset<len(raw):
        separator=raw.index(b" ",offset)
        end=raw.index(b"\0",separator+1)
        mode=raw[offset:separator].decode("ascii")
        name=raw[separator+1:end].decode("utf-8")
        identifier=raw[end+1:end+21].hex()
        assert len(identifier)==40
        yield mode,name,identifier
        offset=end+21
    assert offset==len(raw)

def refs(directory):
    result={}
    for line in git(directory,"for-each-ref","--format=%(objectname) %(refname:strip=2)","refs/heads").decode().splitlines():
        head,name=line.split(" ",1)
        result[name]=head
    return result

def inspect(directory, selected, pulls, root_cache, file_cache):
    observed=refs(directory)
    heads={number:observed["main" if number==0 else "pr-"+str(number)] for number in selected}
    roots={}
    for identifier,kind,raw in objects(directory,heads.values(),128):
        assert kind=="commit"
        first=raw.split(b"\n",1)[0].decode("ascii")
        assert first.startswith("tree ")
        roots[identifier]=first[5:]
    for identifier,kind,raw in objects(directory,[tree for tree in roots.values() if tree not in root_cache],64):
        assert kind=="tree"
        root_cache[identifier]={name:oid for mode,name,oid in tree_entries(raw)
                                if mode=="40000" and name in {"proofs","reductions"}}
    required=[tree for root in roots.values() for tree in root_cache[root].values() if tree not in file_cache]
    marker=(" "+TARGET).encode("ascii")
    for identifier,kind,raw in objects(directory,required):
        assert kind=="tree"
        file_cache[identifier]=({name:oid for mode,name,oid in tree_entries(raw)
                                if name.startswith(TARGET)} if marker in raw else {})
    rows=[]
    for number,head in heads.items():
        root=roots[head]
        matched={}
        for name,tree in root_cache[root].items():
            matched.update({name+"/"+path:oid for path,oid in file_cache[tree].items()})
        rows.append({"number":number,"observed_head":head,"metadata_head":pulls[number]["head"] if number else None,
                     "root_tree":root,"directory_trees":root_cache[root],"matches":matched,"method":"git-tree"})
    return rows

def unavailable_files(number):
    before=api("pulls/"+str(number),"missing-"+str(number)+"-before")
    if number==90717 and before["head"]["sha"]=="bbef9fd3bdeb38294df4d7ffb0be482b4cb2deff":
        pin="b15e78927349e188c38f6a7a17f0296f461b07b0"
        path="research/math-fleet/workers/w47/publication/h3-audit-assist/pr90717/original.diff"
        url="https://raw.githubusercontent.com/tharunekam/math-work/"+pin+"/"+path
        with urllib.request.urlopen(url,timeout=45) as response:
            raw=response.read()
        if digest(raw)!="9c2ab81a4eb17fea16c269c5c09657cffc3fd0bbc007cfaa3da7ae06f03fce5a":
            raise ValueError("the archived complete missing-ref diff has changed")
        (OUT/("missing-"+str(number)+".diff.gz")).write_bytes(gzip.compress(raw,mtime=0))
        headers=[line for line in raw.decode("utf-8").splitlines() if line.startswith("diff --git ")]
        expected="diff --git a/proofs/OeisA7918.conjecture2.R1.H2.R1.H1.lean b/proofs/OeisA7918.conjecture2.R1.H2.R1.H1.lean"
        if headers!=[expected] or before["changed_files"]!=1:
            raise ValueError("the archived exact diff no longer covers the complete PR")
        after=api("pulls/"+str(number),"missing-"+str(number)+"-after")
        if before["head"]["sha"]!=after["head"]["sha"] or after["changed_files"]!=1:
            raise RuntimeError("missing-ref PR changed during exact archived diff verification")
        return {"number":number,"observed_head":after["head"]["sha"],"metadata_head":after["head"]["sha"],
                "state":after["state"],"files":1,"matches":{},"method":"complete-pinned-diff",
                "archive_commit":pin,"diff_sha256":digest(raw),
                "scope":"Complete authenticated diff at the unchanged current PR head."}
    page=1
    files=[]
    while True:
        rows=api("pulls/"+str(number)+"/files?per_page=100&page="+str(page),
                 "missing-"+str(number)+"-files-"+str(page))
        assert isinstance(rows,list)
        files.extend(rows)
        if len(rows)<100:
            break
        page+=1
    after=api("pulls/"+str(number),"missing-"+str(number)+"-after")
    if before["head"]["sha"]!=after["head"]["sha"]:
        raise RuntimeError("missing-ref PR changed during the exact file read")
    if len(files)!=after["changed_files"]:
        raise RuntimeError("GitHub file pagination did not cover every changed file")
    matched={row["filename"]:row.get("sha") for row in files
             if row["filename"].startswith(("proofs/"+TARGET,"reductions/"+TARGET))}
    return {"number":number,"observed_head":after["head"]["sha"],"metadata_head":after["head"]["sha"],
            "state":after["state"],"files":len(files),"matches":matched,"method":"all-changed-files-api",
            "scope":"All changed filenames on the stable PR head. Current main is inspected separately."}

def advertise(directory, label, timeout):
    raw=git(directory,"ls-remote","--refs","origin","refs/pull/*/head","refs/heads/main",timeout=timeout)
    (OUT/(label+".txt")).write_bytes(raw)
    pulls={}
    main=None
    for line in raw.decode().splitlines():
        head,ref=line.split("\t")
        if ref=="refs/heads/main":
            main=head
        else:
            match=re.fullmatch(r"refs/pull/(\d+)/head",ref)
            if match:
                pulls[int(match.group(1))]=head
    if main is None:
        raise RuntimeError("current main absent from the actual Git advertisement")
    return pulls,main

def progress_summary(pulls, completed, advertised, main_head, opening, ending=None):
    remaining=[]
    for number,row in pulls.items():
        expected=advertised.get(number,row["head"])
        if number not in completed or completed[number]["observed_head"]!=expected:
            remaining.append(number)
    main_covered=0 in completed and completed[0]["observed_head"]==main_head
    fresh=bool(opening["complete"] and ending and ending.get("complete") and ending.get("advertisement_complete"))
    complete=not remaining and main_covered and fresh
    remaining_set=set(remaining)
    return {"observed_utc":now(),"harness_commit":os.environ["HARNESS_PIN"],
            "baseline_tree":BASELINE_TREE,"run_id":os.environ["GITHUB_RUN_ID"],
            "source_archive_commit":"fd6f2b8f52bfa12de4b95cec7951f31e66febd9a",
            "open_PR_union":len(pulls),"covered_PRs":sum(n!=0 and n not in remaining_set for n in completed),
            "current_main_covered":main_covered,"remaining":remaining,
            "complete":complete,"matches":[row for row in completed.values() if row["matches"]],
            "opening_refresh":opening,"ending_refresh":ending,
            "seconds":round(time.monotonic()-STARTED,3),
            "status":"COMPLETE" if complete else "CHECKPOINT_CONTINUATION_REQUIRED"}

def main():
    actual=git(SOURCE,"rev-parse","HEAD").decode().strip()
    if actual!=os.environ["HARNESS_PIN"]:
        raise ValueError("source checkout differs from its immutable pin")
    baseline=git(SOURCE,"rev-parse","HEAD:"+BASELINE.as_posix()).decode().strip()
    if baseline!=BASELINE_TREE:
        raise ValueError("cached full metadata archive differs from its authenticated Git tree")
    pulls={}
    pages=sorted((SOURCE/BASELINE).glob("upstream-open-pass-*-page-*.json.gz"),
                 key=lambda p:tuple(map(int,re.search(r"pass-(\d+)-page-(\d+)",p.name).groups())))
    archive=[]
    for path in pages:
        compressed=path.read_bytes()
        rows=json.loads(gzip.decompress(compressed))
        archive.append({"name":path.name,"sha256":digest(compressed),"rows":len(rows)})
        for item in rows:
            pulls[item["number"]]=row_of(item)
    if len(pages)!=1008 or len(pulls)!=50380:
        raise ValueError("the preserved two-pass universe is incomplete")
    opening=refresh(pulls,"recent-open-before",STARTED+BUDGET-180)
    metadata_candidates=[{key:row[key] for key in ["number","head","title","head_ref","url","updated_at"]}
        for row in pulls.values() if "oeis-a059958" in (row["title"]+" "+row["body"]+" "+row["head_ref"]).lower()]
    save("metadata-candidates.json",metadata_candidates)
    save("baseline-authentication.json",{"commit":"fd6f2b8f52bfa12de4b95cec7951f31e66febd9a",
        "tree":baseline,"pages":archive,"baseline_union":50380,"refreshed_union":len(pulls),"opening_refresh":opening})
    directory=ROOT/"upstream-recovery"
    directory.mkdir()
    git(directory,"init","--bare","-q")
    git(directory,"remote","add","origin","https://github.com/lefttosolve2/open-math-agents.git")
    advertised,main_head=advertise(directory,"advertised-refs-before",180)
    completed={}
    prior_files=[]
    previous_paths={path.as_posix():path for base in [SOURCE,EVIDENCE]
                    for path in (base/RECOVERY/"native").glob("*/attempt-*/completed-*.json.gz")}
    for path in sorted(previous_paths.values()):
        compressed=path.read_bytes()
        rows=json.loads(gzip.decompress(compressed))
        prior_files.append({"path":path.as_posix(),"sha256":digest(compressed),"rows":len(rows)})
        for row in rows:
            number=row["number"]
            expected=main_head if number==0 else advertised.get(number,pulls.get(number,{}).get("head"))
            if row["observed_head"]==expected:
                completed[number]=row
    missing=[number for number in pulls if number not in advertised and number not in completed]
    candidate_ids={row["number"] for row in metadata_candidates}
    pending=sorted((number for number in pulls if number in advertised and number not in completed),
                   key=lambda number:(number not in candidate_ids,number))
    if 0 not in completed:
        pending.insert(0,0)
    save("resume-plan.json",{"observed_utc":now(),"prior_files":prior_files,"open_union":len(pulls),
        "advertised_pull_heads":len(advertised),"pending_git":len(pending),"pending_missing_refs":missing,
        "already_covered":len(completed),"main_head":main_head})
    print(json.dumps({"stage":"advertised","open_union":len(pulls),"pending_git":len(pending),
                      "missing_refs":len(missing),"already_covered":len(completed)}),flush=True)
    save("summary.json",progress_summary(pulls,completed,advertised,main_head,opening))
    checkpoint("authenticated-plan")
    root_cache={}
    file_cache={}
    batch_index=0
    while (pending or missing) and time.monotonic()-STARTED<BUDGET-100:
        selected=pending[:BATCH]
        if selected:
            specs=["+refs/heads/main:refs/heads/main" if n==0 else
                   "+refs/pull/"+str(n)+"/head:refs/heads/pr-"+str(n) for n in selected]
            remaining=BUDGET-(time.monotonic()-STARTED)
            try:
                git(directory,"-c","protocol.version=2","fetch","-q","--no-tags","--depth=1",
                    "--filter=blob:none","--stdin","origin",data=("\n".join(specs)+"\n").encode(),
                    timeout=min(180,remaining-60))
            except RuntimeError as error:
                match=re.search(r"couldn't find remote ref refs/pull/(\d+)/head",str(error))
                if not match:
                    raise
                number=int(match.group(1))
                if number not in pending:
                    raise
                pending.remove(number)
                advertised.pop(number,None)
                if number not in missing:
                    missing.append(number)
                save("summary.json",progress_summary(pulls,completed,advertised,main_head,opening))
                checkpoint("ref-disappeared-"+str(number))
                continue
            records=inspect(directory,selected,pulls,root_cache,file_cache)
            pending=pending[len(selected):]
        else:
            records=[]
        for number in missing[:4]:
            if time.monotonic()-STARTED>BUDGET-100:
                break
            row=unavailable_files(number)
            records.append(row)
            pulls[number]["head"]=row["observed_head"]
            missing.remove(number)
        for row in records:
            completed[row["number"]]=row
        raw=json.dumps(records,separators=(",",":"),ensure_ascii=False).encode("utf-8")
        name="completed-"+str(batch_index).zfill(4)+".json.gz"
        (OUT/name).write_bytes(gzip.compress(raw,mtime=0))
        print(json.dumps({"stage":"batch","batch":batch_index,"records":len(records),
                          "covered":len(completed),"remaining_git":len(pending),"remaining_missing":len(missing),
                          "seconds":round(time.monotonic()-STARTED,3)}),flush=True)
        save("summary.json",progress_summary(pulls,completed,advertised,main_head,opening))
        checkpoint("batch-"+str(batch_index))
        batch_index+=1
    ending=refresh(pulls,"recent-open-after",STARTED+BUDGET-35)
    ending["advertisement_complete"]=False
    if time.monotonic()<STARTED+BUDGET-20:
        advertised,main_head=advertise(directory,"advertised-refs-after",
            max(5,min(90,STARTED+BUDGET-time.monotonic()-10)))
        ending["advertisement_complete"]=True
    summary=progress_summary(pulls,completed,advertised,main_head,opening,ending)
    save("summary.json",summary)
    checkpoint("complete" if summary["complete"] else "bounded-continuation")
    print(json.dumps({key:value for key,value in summary.items() if key!="remaining"}),flush=True)

if __name__=="__main__":
    try:
        main()
    except Exception as error:
        save("failure.json",{"observed_utc":now(),"error":repr(error),"complete":False})
        checkpoint("diagnostic")
        raise
