"""Read the complete fleet and submission-fork snapshots for the registered W114 positive witness and its ancestors."""
import argparse
import collections
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

PREFIX = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
CANDIDATES = [PREFIX]
FAMILY_BYTES=b"Erdos1052"
FAMILY_PREFIXES=("Erdos1052.erdos_1052",)
IDS = re.compile(r"Erdos1052\.erdos_1052(?:\.(?:R|H)\d+)*")
ANCESTORS = set()
for candidate in CANDIDATES:
    parts = candidate.split(".")
    ANCESTORS.update(".".join(parts[:i+1]) for i in range(1,len(parts))
                     if i==1 or parts[i].startswith("H"))
FLEET = "https://github.com/tharunekam/math-work.git"
FORK = "https://github.com/tharunekam/open-math-agents.git"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"

def git(repo, *args, data=None):
    command = ["git"]
    if repo is not None:
        command.extend(["-C", str(repo)])
    return subprocess.check_output([*command, *args], input=data, timeout=360)

def list_refs(url, patterns):
    rows = git(None, "ls-remote", "--heads", url, *patterns).decode().splitlines()
    return {ref:sha for sha,ref in (line.split() for line in rows)}

def init_repo(repo, remote):
    git(None, "init", "--quiet", "--bare", str(repo))
    git(repo, "remote", "add", "origin", remote)
    git(repo, "config", "remote.origin.promisor", "true")
    git(repo, "config", "remote.origin.partialclonefilter", "tree:0")
    git(repo, "config", "gc.auto", "0")

def fetch(repo, ids, filter_spec="tree:0", commits=False, remote="origin"):
    ordered = sorted(set(ids))
    if not ordered:
        return
    check = subprocess.run(["git","--no-lazy-fetch","-C",str(repo),"cat-file","--batch-check"],
                           input=("\n".join(ordered)+"\n").encode(), capture_output=True, check=True)
    missing = [line.split()[0].decode() for line in check.stdout.splitlines() if line.endswith(b" missing")]
    for start in range(0,len(missing),100):
        args = ["-c","protocol.version=2","fetch","--quiet","--no-auto-maintenance","--no-tags",
                "--no-write-fetch-head","--filter="+filter_spec]
        if commits:
            args.append("--depth=1")
        args.extend(["--stdin",remote])
        git(repo,*args,data=("\n".join(missing[start:start+100])+"\n").encode())

def objects(repo, ids):
    ordered = list(dict.fromkeys(ids))
    if not ordered:
        return
    with tempfile.TemporaryFile() as request:
        request.write(("\n".join(ordered)+"\n").encode())
        request.seek(0)
        reader = subprocess.Popen(["git","--no-lazy-fetch","-C",str(repo),"cat-file","--batch"],
                                  stdin=request, stdout=subprocess.PIPE)
        assert reader.stdout
        for sha in ordered:
            header = reader.stdout.readline().split()
            if len(header)!=3 or header[0].decode()!=sha:
                raise RuntimeError("unread Git object "+sha)
            raw = reader.stdout.read(int(header[2]))
            if len(raw)!=int(header[2]) or reader.stdout.read(1)!=b"\n":
                raise ValueError("incomplete Git object "+sha)
            yield sha, raw
        if reader.wait():
            raise RuntimeError("Git object reader failed")

def tree_entries(raw):
    index = 0
    while index < len(raw):
        end = raw.index(b"\0",index)
        mode,name = raw[index:end].split(b" ",1)
        yield mode.decode(),name.decode(),raw[end+1:end+21].hex()
        index = end+21
    if index!=len(raw):
        raise ValueError("truncated Git tree")

def interesting(id):
    return id in ANCESTORS or any(id.startswith(c+".") for c in CANDIDATES)

def manifest(path):
    n = path.rsplit("/",1)[-1].lower()
    if n in {"claim","claim.md","claims.md","claim.json","claims.json","state.json","control.json",
             "manifest.json","target.json","problem.json","ready.json","submitted.json","delivery.json"}:
        return True
    return n.endswith((".json",".md",".tsv",".jsonl")) and any(
        word in n for word in ("claim","handoff","publish","reservation","delivery"))

def dump(target, obj):
    data = json.dumps(obj,separators=(",",":")).encode()
    target.write_bytes(gzip.compress(data,compresslevel=8,mtime=0))

def workers(out):
    refs = list_refs(FLEET,["research/math-fleet/*"])
    repo = Path("fleet.git"); init_repo(repo,FLEET)
    fetch(repo, refs.values(), "blob:none", True)
    paths = collections.defaultdict(lambda:collections.defaultdict(set))
    filenames = collections.defaultdict(lambda:collections.defaultdict(set))
    for ix,(ref,sha) in enumerate(refs.items()):
        lines = git(repo,"ls-tree","-r","-z",sha).split(b"\0")
        for line in lines:
            if not line:
                continue
            meta,bpath = line.split(b"\t",1)
            path = bpath.decode()
            if meta.split()[1]!=b"blob":
                continue
            obj = meta.split()[2].decode()
            if FAMILY_BYTES in bpath:
                for t in {i for i in IDS.findall(path) if interesting(i)}:
                    filenames[t][path+" "+obj].add(ref)
            if manifest(path):
                paths[obj][path].add(ref)
        if (ix+1)%30==0:
            print("Inspected complete trees",ix+1,flush=True)
    fetch(repo,paths)
    matches = {}
    required_bytes = 0
    for sha,raw in objects(repo,paths):
        required_bytes += len(raw)
        if FAMILY_BYTES not in raw:
            continue
        text = raw.decode(errors="replace")
        found = sorted({i for i in IDS.findall(text) if interesting(i)})
        if not found:
            continue
        scope = {}
        try:
            data = json.loads(text)
            if isinstance(data,dict):
                for key in ("task","target","problem","problem_id","problemId","status","phase","source",
                            "proof_path","upstream_path","claimed_at","expires_at","worker","worker_branch"):
                    v=data.get(key)
                    if isinstance(v,str) and len(v)<240:
                        scope[key]=v
        except ValueError:
            pass
        matches[sha] = {"ids":found,"scope":scope,"files":{p:sorted(r) for p,r in paths[sha].items()}}
    result = {"heads":refs,"worker_head_count":len(refs),"unique_manifest_blobs":len(paths),
              "manifest_bytes_read":required_bytes,"matching_manifests":matches,
              "matching_paths":{t:{p:sorted(rs) for p,rs in d.items()} for t,d in filenames.items()},
              "candidates":CANDIDATES,"ancestors":sorted(ANCESTORS),"ending_refs":list_refs(FLEET,["research/math-fleet/*"])}
    dump(out/"workers.json.gz",result)
    print("Scanned",len(refs),"full branch trees and",len(paths),"distinct claim/handoff documents",flush=True)

def fork(out):
    refs = list_refs(FORK,[])
    main = list_refs(UPSTREAM,["main"])["refs/heads/main"]
    repo = Path("fork.git"); init_repo(repo,FORK)
    fetch(repo,refs.values(),commits=True)
    fetch(repo,[main],commits=True,remote=UPSTREAM)
    allrefs = {**refs,"canonical":main}
    commits = {s:b.splitlines()[0].split()[1].decode() for s,b in objects(repo,allrefs.values())}
    roots = {r:commits[c] for r,c in allrefs.items()}
    fetch(repo,roots.values())
    root_folders = {s:{n:h for m,n,h in tree_entries(b) if n in {"reductions","proofs"}}
                    for s,b in objects(repo,roots.values())}
    folders = {ref:root_folders[t] for ref,t in roots.items()}
    directory_ids = {v for d in folders.values() for v in d.values()}
    fetch(repo,directory_ids)
    names = {}
    for sha,raw in objects(repo,directory_ids):
        files = {}
        for _,name,obj in tree_entries(raw):
            if not name.startswith(FAMILY_PREFIXES) or not name.endswith(".lean"):
                continue
            id = name[:-5]
            parent = id.rsplit(".R",1)[0] if re.search(r"\.R\d+$",id) else None
            if interesting(id) or parent in ANCESTORS:
                files[name]=obj
        names[sha]=files
    def scoped(dirs):
        return {dir+"/"+p:h for dir,tr in dirs.items() for p,h in names[tr].items()}
    baseline=scoped(folders["canonical"])
    diffs = {}
    for ref in refs:
        content=scoped(folders[ref])
        changed={p:v for p,v in content.items() if baseline.get(p)!=v}
        if changed:
            diffs[ref]={"head":refs[ref],"files":changed}
    result = {"canonical":main,"canonical_relevant_files":baseline,"heads":refs,"ending_refs":list_refs(FORK,[]),
              "fork_branches":len(refs),"distinct_submission_directories":len(directory_ids),"candidates":CANDIDATES,
              "material_fork_files":diffs}
    dump(out/"fork.json.gz",result)
    print("Scanned",len(refs),"fork branches and",len(directory_ids),"distinct submission directories",flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind",choices=["workers","fork"])
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    {"workers":workers,"fork":fork}[args.kind](args.output)
