"""Retire superseded queued W402 checks only after confirming their exact replacements."""
import json
import os
import urllib.parse
import urllib.request
from urllib.error import HTTPError

root = "https://api.github.com/repos/tharunekam/math-work/actions/runs"
headers = {"Authorization":"Bearer " + os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json"}
branch = "research/math-fleet/w402"

def read(suffix):
    with urllib.request.urlopen(urllib.request.Request(root + suffix, headers=headers), timeout=15) as response:
        return json.load(response)

def retire(number, stale, workflow, successor):
    old = read("/" + str(number))
    if (old["repository"]["full_name"] != "tharunekam/math-work" or old["head_branch"] != branch
            or old["path"] != workflow or old["head_sha"] != stale or old["status"] != "queued"):
        return
    found = read("?" + urllib.parse.urlencode({"head_sha":successor, "per_page":30}))["workflow_runs"]
    if not any(run["head_branch"] == branch and run["path"] == workflow and run["head_sha"] == successor
               and (run["status"] in {"queued","in_progress"} or run["conclusion"] == "success") for run in found):
        return
    req = urllib.request.Request(root + "/" + str(number) + "/cancel", data=b"", method="POST", headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=15) as response:
            print(number, response.status)
    except HTTPError as err:
        if err.code != 409:
            raise

geometry = ".github/workflows/w402-ball-geometry.yml"
current = os.environ["GITHUB_SHA"]
for number, source in [(47733016691,"96bf3780c72240ddd28419ca84b882ffd33f30e9"),(47736173675,"3cb058de99dd337040b14eaf19557f2ade284783"),
                       (47737106163,"2b65eb30fc21bd5e4bde602f5266db046e481508")]:
    retire(number, source, geometry, current)
retire(47732487223, "da879c562426afdfaf5856d6c0ba5af1cd75f09c", ".github/workflows/w402-ball-resolution.yml", current)
retire(47717573964, "511e87cf277185f2ff3f429a448c19056ff64496",
       ".github/workflows/w402-typed-degree-stock.yml", "b11c096686266c10e7829c4df866391328d62f4b")
