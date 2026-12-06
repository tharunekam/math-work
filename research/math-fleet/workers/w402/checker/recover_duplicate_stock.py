"""Cancel only untouched duplicate legacy W402 jobs spawned by the shared runner timing guard."""
import json
import os
import urllib.request

repository = "tharunekam/math-work"
branch = "research/math-fleet/w402"
source = "367098ee5885846f64a1695857b1db80f1852776"
runs = {47667637192:"w402-seven-graph",47667637308:"w402-full-packet",
        47667637309:"w402-paired-stock",47667637207:"w402-direct-graph"}
def api(route, method="GET"):
    request=urllib.request.Request("https://api.github.com/repos/"+repository+"/"+route,method=method,
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json",
                 "User-Agent":"w402-owned-run-cleanup"})
    with urllib.request.urlopen(request,timeout=20) as response:
        raw=response.read()
        return json.loads(raw) if raw else {"status":response.status}
for run, workflow in runs.items():
    route = "actions/runs/"+str(run)
    meta = api(route)
    if (meta["head_sha"]!=source or meta["head_branch"]!=branch or meta["repository"]["full_name"]!=repository
        or meta["path"]!=".github/workflows/"+workflow+".yml"):
        raise ValueError("unexpected run identity")
    jobs = api(route+"/jobs?per_page=100")["jobs"]
    if meta["status"]=="queued" and all(job["status"]=="queued" for job in jobs):
        print(run,workflow,"cancelled",api(route+"/cancel","POST"),flush=True)
    else:
        print(run,workflow,meta["status"],"preserved",flush=True)
