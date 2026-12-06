"""Check every worker's claim and state and all 143 released paths at one upstream commit."""
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

WORK = "https://github.com/tharunekam/math-work.git"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
TARGETS = ("oeis-a085807", "oeis-a392775", "mo-207565", "oeis-a234308", "oeis-a237016", "oeis-a253176", "mo-376777")

def git(repo, *args, payload=None):
    return subprocess.run(["git","-C",str(repo),*args],input=payload,check=True,
                          stdout=subprocess.PIPE,timeout=240).stdout

def lookup(repo, ref, paths):
    records = {}
    for node in git(repo,"ls-tree","-z","-r",ref,"--",*paths).split(b"\0"):
        if node:
            meta, name = node.split(b"\t",1)
            records[name.decode()] = meta.split()[2].decode()
    return records

def main():
    with TemporaryDirectory() as tmp:
        repo=Path(tmp)
        git(repo,"init","--bare","--quiet")
        git(repo,"remote","add","work",WORK)
        git(repo,"-c","protocol.version=2","fetch","--no-tags","--depth=1","--filter=blob:none","work",
            "+refs/heads/research/math-fleet/w*:refs/scan/workers/w*",
            "refs/heads/main:refs/scan/intake","refs/heads/agent-operations:refs/scan/operations",
            "refs/heads/math-fleet-control:refs/scan/legacy")
        refs=git(repo,"for-each-ref","--format=%(refname:short) %(objectname)","refs/scan/workers").decode().splitlines()
        worker_files={}
        blobs=set()
        no_state=[]
        for entry in refs:
            ref, sha=entry.rsplit(" ",1)
            worker=ref.rsplit("/",1)[-1]
            if not worker.startswith("w") or not worker[1:].isdigit():
                continue
            base=f"research/math-fleet/workers/{worker}/"
            items=lookup(repo,sha,[base+"CLAIM.json",base+"STATE.json"])
            worker_files[worker]={"head":sha,"files":items}
            blobs.update(items.values())
            if not items:
                no_state.append(worker)
        paths={"refs/scan/intake":"verification/oma-publication/ready.json",
               "refs/scan/operations":"research/agent-operations/CONTROL.json",
               "refs/scan/legacy":"research/math-fleet/CONTROL.json"}
        registry_oids={ref:lookup(repo,ref,[path])[path] for ref,path in paths.items()}
        blobs.update(registry_oids.values())
        if blobs:
            git(repo,"-c","protocol.version=2","fetch","--no-tags","--no-write-fetch-head","--stdin","work",
                payload=("\n".join(sorted(blobs))+"\n").encode())
        texts={oid:git(repo,"cat-file","blob",oid).decode() for oid in blobs}
        live={target:{worker:[p for p,oid in data["files"].items() if target in texts[oid].lower()]
                      for worker,data in worker_files.items() if any(target in texts[oid].lower() for oid in data["files"].values())}
              for target in TARGETS}
        registries={ref:{"blob":oid,"target_mentions":[target for target in TARGETS if target in texts[oid].lower()]} for ref,oid in registry_oids.items()}
        intake=json.loads(texts[registry_oids["refs/scan/intake"]])["files"]
        git(repo,"-c","protocol.version=2","fetch","--no-tags","--depth=1","--filter=blob:none",UPSTREAM,
            "refs/heads/main:refs/scan/upstream")
        upstream=git(repo,"rev-parse","refs/scan/upstream").decode().strip()
        received=lookup(repo,upstream,[e["path"] for e in intake])
        inventory=[{"path":e["path"],"source":e["blob"],"canonical":received.get(e["path"]),
                    "comparison":"MATCH" if received.get(e["path"])==e["blob"] else
                    "DIFFERENT" if e["path"] in received else "ABSENT"} for e in intake]
        doc={"time":datetime.now(timezone.utc).isoformat(),"canonical":upstream,
             "intake":git(repo,"rev-parse","refs/scan/intake").decode().strip(),"registry":registries,
             "exact_worker_mentions":live,"missing_claim_and_state":no_state,"workers":worker_files,
             "inventory":inventory}
        if len(worker_files)<2 or not inventory:
            raise ValueError("unexpected empty reference or intake list")
        output=Path("site-results");output.mkdir(exist_ok=True)
        (output/"worker-and-canonical.json").write_text(json.dumps(doc,indent=2)+"\n")
        print(json.dumps({k:v for k,v in doc.items() if k not in ("workers","inventory")}))
        print("CANONICAL_INTAKE_BEGIN")
        print(json.dumps(inventory))
        print("CANONICAL_INTAKE_END")
        print("Audited workers",len(worker_files))
if __name__=="__main__":
    main()
