"""Inspect live priority for newly canonical roots/children and every submission-fork head."""
import concurrent.futures
import json
from pathlib import Path
import re
import subprocess
import sys
import urllib.parse
from datetime import datetime, timezone

OUT = Path("result")
OUT.mkdir(exist_ok=True)
BASE = "https://www.lefttosolve.com/api/"
PINNED = [
    "oeis-a330073.R1.H1.R1.H1",
    "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1",
    "arxiv-2501.00250",
    "Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1",
    "oeis-a246780.R3.H1",
    "oeis-a246780.R3.H2",
]


def stamp():
    return datetime.now(timezone.utc).isoformat()


def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


def git(folder, *args):
    return subprocess.check_output(["git", "-c", "gc.auto=0", "-C", str(folder), *args],
                                  text=True, timeout=300)


def canon():
    subprocess.run(["git", "clone", "--bare", "--filter=blob:none", "--depth=50", "--branch", "main",
                    "--single-branch", "https://github.com/lefttosolve2/open-math-agents.git", "canon"],
                   check=True, timeout=300)
    repo = Path("canon")
    tip = git(repo, "rev-parse", "HEAD").strip()
    paths = git(repo, "log", "-45", "--format=", "--name-only", "--diff-filter=A", "--",
                "reductions", "statements").splitlines()
    topics = dict.fromkeys(PINNED)
    for path in dict.fromkeys(p for p in paths if p.endswith(".lean")):
        if len(topics) >= 32:
            break
        ident = Path(path).stem
        if path.startswith("statements/"):
            topics.setdefault(ident, None)
        else:
            text = git(repo, "show", "HEAD:"+path)
            for n in re.findall(r"(?m)^\s*def\s+H([1-9][0-9]*)\s*:\s*Prop", text):
                topics.setdefault(f"{ident}.H{n}", None)
    typed = {}
    for ident in topics:
        ancestors = re.split(r"\.R[0-9]+\.H[0-9]+", ident)
        proofs = [ident]
        if len(ancestors)>1:
            cuts = [m.start() for m in re.finditer(r"\.R[0-9]+\.H[0-9]+", ident)]
            proofs.extend(ident[:cut] for cut in cuts)
        typed[ident] = sorted({f"proofs/{x}.lean" for x in proofs}
                              | {f"reductions/{ident}.R{k}.lean" for k in range(1,5)})
    unique = sorted({p for vals in typed.values() for p in vals})
    present = git(repo, "ls-tree", "-r", "HEAD", "--", *unique).splitlines()
    save("targets.json", {"timestamp":stamp(),"main":tip,"topics":typed,"canonical_paths":present})
    print("CANONICAL", tip, "subjects",len(topics),"unique paths",len(unique), flush=True)


def site():
    data=json.loads((OUT/"targets.json").read_text())
    topics=data["topics"]
    unique=sorted({p for vals in topics.values() for p in vals})
    chunks=[]
    pending=[]
    for path in unique:
        trial=pending+[path]
        if len(trial)>75 or len(urllib.parse.urlencode({"paths":",".join(trial)}))>6300:
            chunks.append(pending)
            pending=[path]
        else:
            pending=trial
    if pending:
        chunks.append(pending)
    work=[("desk-"+ident, BASE+"problems/"+ident, ident) for ident in topics]
    for i, paths in enumerate(chunks):
        for key,route,options in [("signed","queue",{}),("public-a","pending",{"by":"tharunekam"}),
                                  ("public-b","pending",{"by":"longvvy"})]:
            work.append((f"{key}-{i}", BASE+route+"?"+urllib.parse.urlencode(
                {"view":"earliest","paths":",".join(paths),**options}), None))
    def inspect(item):
        key,url,ident=item
        try:
            raw=subprocess.check_output(["curl","-fsSL","--connect-timeout","12","--max-time","60",
                "-A","open-math-fleet-public-intake",url],text=True,stderr=subprocess.PIPE,timeout=65)
            value=json.loads(raw)
            if ident:
                assert value["id"]==ident
                print("DESK", ident, {f:value[f] for f in ("solved","refuted","blocked","liveAgents")}, flush=True)
            else:
                assert isinstance(value["earliest"],dict)
                print("FILING",key,json.dumps(value["earliest"],separators=(",",":")),flush=True)
            save(key+".json",{"at":stamp(),"url":url,"value":value})
            return True
        except Exception as exc:
            save(key+".json",{"at":stamp(),"url":url,"error":str(exc)})
            print("UNKNOWN",key,str(exc),flush=True)
            return False
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        complete=list(pool.map(inspect,work))
    if not all(complete):
        raise RuntimeError(f"{complete.count(False)} priority requests need retry")


def fork():
    manifest=json.loads((OUT/"targets.json").read_text())
    paths=sorted({p for v in manifest["topics"].values() for p in v})
    subprocess.run(["git","init","--bare","fork"],check=True)
    repo=Path("fork")
    git(repo,"remote","add","origin","https://github.com/tharunekam/open-math-agents.git")
    git(repo,"config","remote.origin.promisor","true")
    git(repo,"config","remote.origin.partialclonefilter","blob:none")
    git(repo,"fetch","--no-tags","--depth=1","--filter=blob:none","origin","+refs/heads/*:refs/heads/*")
    refs={name:sha for name,sha in (line.split() for line in
          git(repo,"for-each-ref","--format=%(refname:short) %(objectname)","refs/heads").splitlines())}
    if not refs:
        raise RuntimeError("missing fork snapshot")
    matches={}
    for sha in sorted(set(refs.values())):
        found=git(repo,"ls-tree","-r",sha,"--",*paths).splitlines()
        if found:
            matches[sha]=found
    save("fork.json",{"at":stamp(),"refs":refs,"matches":matches})
    print("FORK",len(refs),"branches",len(set(refs.values())),"tip trees",len(matches),"with relevant paths",flush=True)


{"canon":canon,"site":site,"fork":fork}[sys.argv[1]]()
