"""Inventory canonical Jacobsthal reductions and reconcile the verified W241 signed packet."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from urllib.parse import urlencode
import hashlib
import json
import re
import subprocess

ROOT=Path("canonical")
RESULT=Path("results")
RESULT.mkdir(exist_ok=True)
W241="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1"
GROUP=["reductions/"+W241+".lean"]+["proofs/"+W241+".H"+str(i)+".lean" for i in range(1,5)]
TARGET="Erdos687.erdos_687.parts.iii.R5.H2.R1.H1"
FAMILIES=("Erdos687.erdos_687.parts.iii","Erdos687.erdos_687.parts.ii.","Erdos970.erdos_970")


def stamp():
    return datetime.now(timezone.utc).isoformat()


def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args],text=True).strip()


def save(name,data):
    (RESULT/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")


def log_summary(value):
    if isinstance(value, str) and len(value) > 512:
        return {"characters": len(value), "sha256": hashlib.sha256(value.encode()).hexdigest()}
    if isinstance(value, dict):
        return {key: log_summary(item) for key, item in value.items()}
    if isinstance(value, list):
        return {"count": len(value), "first": [log_summary(item) for item in value[:12]]}
    return value


def main():
    subprocess.run(["git","clone","--depth=1","--single-branch","--branch","main","--filter=blob:none",
        "--no-checkout","https://github.com/lefttosolve2/open-math-agents.git",str(ROOT)],check=True,timeout=240)
    head=git("rev-parse","HEAD")
    entries={}
    for directory in ("proofs","reductions"):
        for line in git("ls-tree","HEAD:"+directory).splitlines():
            meta,name=line.split("\t",1)
            if not name.endswith(".lean"):continue
            if name.startswith(FAMILIES) or name in ("Erdos687.erdos_687.parts.ii.lean","Erdos687.erdos_687.variants.iwaniec.lean") or directory+"/"+name in GROUP:
                entries[directory+"/"+name]=meta.split()[-1]
    specs=[p for p in entries if p.startswith("reductions/") and (p.split("/")[-1].startswith(FAMILIES))]
    if not specs:raise ValueError("canonical reduction directory is unexpectedly empty")
    subprocess.run(["git","-C",str(ROOT),"sparse-checkout","set","--no-cone","--stdin"],
        input="".join("/"+p+"\n" for p in specs),text=True,check=True,timeout=240)
    subprocess.run(["git","-C",str(ROOT),"checkout","--detach",head],check=True,timeout=420)
    declarations={}
    for path in specs:
        data=(ROOT/path).read_bytes()
        if hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()!=entries[path]:
            raise ValueError("wrong Git object "+path)
        body=data.decode()
        for match in re.finditer(r"^(?:noncomputable\s+)?def (H[1-4])\s*:\s*Prop\s*:=",body,re.M):
            tail=body[match.end():]
            last=re.search(r"^\s*?(?:/[-*]|--|(?:private\s+)?(?:def|lemma|theorem|end|namespace)\s)",tail,re.M)
            typ=tail[:last.start() if last else len(tail)].strip()
            step=Path(path).stem+"."+match[1]
            declarations[step]={"reduction":path,"blob":entries[path],"type":typ,
                "canonical_proof":entries.get("proofs/"+step+".lean"),
                "child_reductions":[r for r in specs if re.fullmatch(r"reductions/"+re.escape(step)+r"\.R\d+\.lean",r)]}
    save("canonical-family.json",{"observed":stamp(),"canonical":head,"files":entries,"registered_steps":declarations})
    print("canonical",head,"family files",len(entries),"registered hypotheses",len(declarations),flush=True)
    open_family = sorted(step for step, row in declarations.items()
        if step.startswith("Erdos687.erdos_687.parts.iii.") and row["canonical_proof"] is None)
    paths = list(dict.fromkeys(GROUP + ["proofs/" + TARGET + ".lean", "reductions/" + TARGET + ".R1.lean"]
        + ["proofs/" + step + ".lean" for step in open_family]
        + ["reductions/Erdos687.erdos_687.parts.iii.R3.H2.R2.H2.R" + str(i) + ".lean" for i in range(1, 6)]))
    print("FAMILY_PATHS_BEGIN", flush=True)
    print(json.dumps({"canonical": head, "files": entries,
        "registered_steps": {step: {"source": row["blob"], "canonical_proof": row["canonical_proof"],
        "child_reductions": row["child_reductions"]} for step, row in declarations.items()}}, sort_keys=True), flush=True)
    print("FAMILY_PATHS_END", flush=True)
    pending={}
    def fetch(row):
        kind,author=row
        params={"view":"earliest","paths":",".join(paths)}
        if author:params["by"]=author
        url="https://www.lefttosolve.com/api/"+kind+"?"+urlencode(params)
        p=subprocess.run(["curl","-fsSL","--max-time","35","--retry","1",url],capture_output=True)
        if p.returncode:return [kind,author,{"curl_exit":p.returncode}]
        data=json.loads(p.stdout)
        if not isinstance(data.get("earliest"),dict):raise ValueError("invalid publication path response")
        return [kind,author,data]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for kind,author,data in pool.map(fetch,[("queue",""),("pending","tharunekam"),("pending","lefttosolve2")]):
            pending[kind+(":"+author if author else "")]=data
    req=subprocess.run(["curl","-fsSL","--max-time","40","--retry","1",
        "https://www.lefttosolve.com/api/submissions/fe43ccb89e449221d4f9f600"],capture_output=True)
    packet=json.loads(req.stdout) if req.returncode==0 else {"curl_exit":req.returncode}
    save("signed-publication.json",{"observed":stamp(),"head":head,"paths":paths,"upstream":{p:entries.get(p) for p in paths},
        "path_indices":pending,"already_signed_packet":packet})
    for name,rec in pending.items():print(name,"indexed",len(rec.get("earliest",{})),"curl",rec.get("curl_exit",0),flush=True)
    print("PUBLICATION_RESPONSES_BEGIN", flush=True)
    print(json.dumps(log_summary({"canonical":head,"upstream":{p:entries.get(p) for p in paths},
        "path_indices":pending,"signed_packet":packet}), sort_keys=True), flush=True)
    print("PUBLICATION_RESPONSES_END", flush=True)


if __name__=="__main__":
    main()
