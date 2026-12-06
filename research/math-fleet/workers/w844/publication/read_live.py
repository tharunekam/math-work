"""Read official filing priority and physical main for newly checked W844/W854 files."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import base64
import json
import os
import subprocess
import urllib.error
import urllib.parse
import urllib.request

A = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4"
B = A + ".R1.H4.R1.H3.R1"
C = "OeisA247824.conjecture_2.R2.H2.R1.H1"
D = "Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H3"
names = (["reductions/"+A+".R1.lean", "proofs/"+A+".R1.H1.lean", "proofs/"+A+".R1.H2.lean",
          "reductions/"+B+".lean"] + ["proofs/"+B+".H"+str(i)+".lean" for i in range(1,5)] +
         ["proofs/"+C+".lean", "reductions/"+C+".R2.lean", "proofs/"+C+".R2.H1.lean",
          "proofs/"+C+".R2.H2.lean", "proofs/"+D+".lean", "reductions/mo-314229.R2.lean",
          "proofs/mo-314229.R2.H1.lean"])
clock = lambda: datetime.now(timezone.utc).isoformat()
api = "https://api.github.com/repos/lefttosolve2/open-math-agents/"
site = "https://www.lefttosolve.com"

def receive(url, **params):
    if params:
        url += "?" + urllib.parse.urlencode(params)
    headers = {"User-Agent":"math-fleet-publication-check", "Accept":"application/json"}
    if url.startswith(api):
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    request = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.urlopen(request, timeout=25) as response:
            return {"status":response.status, "payload":json.load(response)}
    except urllib.error.HTTPError as error:
        return {"status":error.code, "body":error.read().decode(errors="replace")[:500]}
    except Exception as error:
        return {"error":str(error)}

def main():
    started = clock()
    joined = ",".join(names)
    views = {
        "signed_all": (site+"/api/queue", {"paths":joined, "view":"earliest"}),
        "pending_excluding_tharunekam": (site+"/api/pending", {"by":"tharunekam","paths":joined,"view":"earliest"}),
        "pending_excluding_lefttosolve2": (site+"/api/pending", {"by":"lefttosolve2","paths":joined,"view":"earliest"}),
        "earlier_w844_batch": (site+"/api/submissions/90dabffa4056ba9131aa8546", {}),
        "earlier_joint_batch": (site+"/api/submissions/719d13cd1d0c0900c95e3528", {}),
        "main": (api+"git/ref/heads/main", {}),
    }
    for problem in [C, C+".R2", C+".R2.H1", B+".H1", B+".H2"]:
        views["problem_"+problem] = (site+"/api/problems/"+problem, {})
    with ThreadPoolExecutor(max_workers=6) as pool:
        future = {k:pool.submit(receive,u,**p) for k,(u,p) in views.items()}
        result = {k:f.result() for k,f in future.items()}
        base = result["main"].get("payload",{}).get("object",{}).get("sha")
        controls = ["reductions/OeisA247824.conjecture_2.R2.H2.R1.lean","reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.lean"]
        physical = {}
        if base:
            pending = {p:pool.submit(receive, api+"contents/"+p,ref=base) for p in names+controls}
            for path, check in pending.items():
                row = check.result()
                physical[path] = {"status":row.get("status"), "sha":row.get("payload",{}).get("sha"), "error":row.get("error")}
    receipt = {"started":started,"finished":clock(),"worker":os.environ["GITHUB_SHA"],"expected_handle":"tharunekam",
               "run":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],"paths":names,
               "views":result,"canonical":base,"physical":physical}
    raw = (json.dumps(receipt, indent=2, ensure_ascii=False)+"\n").encode()
    path = "research/math-fleet/workers/w844/publication/live/"+receipt["run"]+"-"+receipt["attempt"]+".json"
    command = ["gh","api","--method","PUT","repos/"+os.environ["GITHUB_REPOSITORY"]+"/contents/"+path,"--input","-"]
    args = {"message":"A247824: archive official sender priority and canonical main for the slope pair and second middle interval [skip ci]",
            "branch":"research/math-fleet/w844","content":base64.b64encode(raw).decode()}
    written = subprocess.run(command,input=json.dumps(args).encode(),capture_output=True)
    if written.returncode:
        raise RuntimeError(written.stderr.decode(errors="replace"))
    print(json.loads(written.stdout)["commit"]["sha"], receipt["finished"], "canonical",base)

if __name__ == "__main__":
    main()
