"""Validate all source hashes, reduction reachability and actual upstream PR phase order."""
import argparse,hashlib,json,tarfile
from pathlib import Path
from batch_plan import make_plan,prerequisite

ROOT="Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1"
def main(preexisting_manifest,physical,out):
 base=json.loads(preexisting_manifest.read_bytes())
 packet=json.loads((physical/"manifest.json").read_bytes())
 cases=packet["physical_cases"]
 assert len(cases)==392 and len(base)==262 and len(packet["paths"])==394
 assert packet["sha256"]=="c3ce79927af536523886d6ed0eace3e31520380dd862f4d3092e13363231e617"
 archive=physical/"sources.tar.xz"
 assert hashlib.file_digest(archive.open("rb"),"sha256").hexdigest()==packet["sha256"]
 actual={}
 with tarfile.open(archive,mode="r|xz") as tar:
    for member in tar:
        assert member.isfile() and member.name not in actual
        actual[member.name]=(hashlib.sha256(tar.extractfile(member).read()).hexdigest(),member.size)
 assert list(actual)==packet["paths"] and {p:t[0] for p,t in actual.items()}==packet["files"]
 allfiles=dict(base)
 for row in cases:
    target=row["file"]
    assert target not in allfiles and actual[target]==(packet["files"][target],row["source_bytes"])
    allfiles[target]=packet["files"][target]
 for t in set(actual)-{r["file"] for r in cases}:
    assert base[t]==actual[t][0]
 parent=prerequisite("proofs/"+ROOT+".lean")
 root_paths={p for p in allfiles if prerequisite(p)==parent}
 assert root_paths=={"reductions/"+ROOT+".R1.lean"}
 children={p:[] for p in allfiles if p.startswith("reductions/")}
 for t in allfiles:
    par=prerequisite(t)
    if par in children:children[par].append(t)
    else:assert par==parent
 encountered=set()
 def walk(t):
    assert t not in encountered;encountered.add(t)
    if t not in children:return
    kids=children[t]
    nums=sorted(int(k.rsplit(".H",1)[1].split(".",1)[0]) for k in kids)
    assert 2<=len(nums)<=4 and nums==list(range(1,len(nums)+1)),(t,nums)
    for k in kids:walk(k)
 walk(next(iter(root_paths)))
 assert len(encountered)==len(allfiles)==654
 staged={parent};owners={};plan=make_plan(allfiles,[],ROOT)
 for part in plan:
    paths=set(part["paths"]); reds={p for p in paths if p.startswith("reductions/")}
    assert 0<len(paths)==len(part["paths"])<=200 and not paths&staged
    assert all(prerequisite(p) in staged for p in reds)
    assert all(prerequisite(p) in staged|reds for p in paths-reds)
    assert set(part["requires_paths"])=={prerequisite(p) for p in paths}-paths
    assert set(part["after"])=={owners[p] for p in part["requires_paths"] if p in owners}
    staged|=paths;owners.update(dict.fromkeys(paths,part["id"]))
 assert staged==set(allfiles)|{parent}
 summary={"root":ROOT,"canonical_region_registration":"05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c",
    "files":len(allfiles),"positive_proofs":len(allfiles)-len(children),"reductions":len(children),
    "c00_sources_sha256_replayed":len(cases),"shared_reductions_replayed":2,"c00_archive_sha256":packet["sha256"],"c00_largest_source_bytes":max(r["source_bytes"] for r in cases),
    "longest_submission_stem":max(len(Path(p).stem) for p in allfiles),
    "public_checker_phase_order_verified":True,"checked_without_preexisting_target_files":True,
    "batches":len(plan),"batch_sizes":[len(b["paths"]) for b in plan],
    "source_inventory_sha256":hashlib.sha256(json.dumps(allfiles,sort_keys=True,separators=(",",":")).encode()).hexdigest()}
 out.mkdir(exist_ok=True,parents=True)
 (out/"files.json").write_text(json.dumps(dict(sorted(allfiles.items())),indent=2)+"\n")
 (out/"batches.json").write_text(json.dumps(plan,indent=2)+"\n")
 (out/"audit.json").write_text(json.dumps(summary,indent=2)+"\n")
 print(json.dumps(summary,indent=2))
if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("others",type=Path);p.add_argument("physical",type=Path);p.add_argument("out",type=Path)
 a=p.parse_args();main(a.others,a.physical,a.out)
