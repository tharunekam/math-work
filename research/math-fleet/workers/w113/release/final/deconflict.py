"""Check the exact registered target inventory against current upstream and both public filing indexes."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request,urlopen
import sys
import time

def groups(paths):
    group=[]
    for p in paths:
        trial=group+[p]
        if group and (len(trial)>100 or len(urlencode({"paths":",".join(trial)}))>4800):
            yield group; group=[p]
        else: group=trial
    if group:yield group

def check_repositories(repo,revision,targets):
    existing={}
    for kind in ("proofs","reductions"):
        data=subprocess.check_output(["git","-C",str(repo),"ls-tree","-z",revision+":"+kind],timeout=300)
        for entry in data.split(b"\0"):
            if not entry:continue
            meta,name=entry.split(b"\t",1);path=kind+"/"+name.decode()
            if path in targets: existing[path]=meta.split()[2].decode()
    return existing

def main(index,repo,upstream,out):
    paths=sorted(json.loads(Path(index).read_bytes()))
    result={"checked_upstream":upstream,"file_count":len(paths),"present_on_main":check_repositories(repo,upstream,set(paths)),
            "queries":[],"failures":[],"pending_matches":{},"queue_matches":{}}
    outfile=Path(out)
    def store():outfile.write_text(json.dumps(result,indent=2)+"\n")
    store()
    for group in groups(paths):
        for kind in ("pending","queue"):
            args={"view":"earliest","paths":",".join(group)}
            if kind=="pending":args["by"]="tharunekam"
            request=Request("https://lefttosolve.com/api/"+kind+"?"+urlencode(args),headers={"User-Agent":"Vega13-publisher"})
            try:
                with urlopen(request,timeout=30) as reply: doc=json.load(reply)
                assert isinstance(doc.get("earliest"),dict)
                if kind=="queue":assert doc["live"] is True
                for key,v in doc["earliest"].items():
                    matches=[p for p in group if p==key or Path(p).stem.lower()==key.lower()]
                    assert len(matches)==1
                    result[kind+"_matches"][matches[0]]=v
                result["queries"].append({"index":kind,"count":len(group),"first":group[0],"last":group[-1],
                                          "as_of":doc.get("asOf"),"returned":len(doc["earliest"])})
            except Exception as e:
                result["failures"].append({"index":kind,"first":group[0],"exception":str(e)})
                store()
                return
            store()
    result["checked_at_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat()
    result["all_requests_completed"]=sum(q["count"] for q in result["queries"])==2*len(paths)
    store()
    print(json.dumps({k:v for k,v in result.items() if k!="queries"}),flush=True)
if __name__=="__main__":main(*sys.argv[1:])
