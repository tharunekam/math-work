"""Save the original completed-run annotations when the job log disappeared."""
from pathlib import Path
import json
import os
import urllib.request

repo="tharunekam/math-work"
def read(path):
    req=urllib.request.Request("https://api.github.com/repos/"+repo+"/"+path,
        headers={"Accept":"application/vnd.github+json","User-Agent":"W51-original-job-annotations"})
    req.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
    with urllib.request.urlopen(req,timeout=120) as response:
        return json.load(response)

run=47641934673
job=146058039387
source="5534b29ba73c661df02d63aa13e9ea7f012a61f7"
record=read(f"actions/jobs/{job}")
assert record["run_id"]==run and record["head_sha"]==source and record["conclusion"]=="failure"
check=read(f"check-runs/{job}")
assert check["head_sha"]==source and check["conclusion"]=="failure"
notes=read(f"check-runs/{job}/annotations?per_page=100")
assert len(notes)==check["output"]["annotations_count"]==1
folder=Path("originals")/str(run)
folder.mkdir(parents=True,exist_ok=True)
receipt={"run":run,"job":job,"source":source,"check_run":check,"job_record":record,
         "annotations":notes,"root_proved":False}
(folder/"original-check-annotation.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print("ORIGINAL_CHECK_ANNOTATIONS",json.dumps(notes,ensure_ascii=True),flush=True)
