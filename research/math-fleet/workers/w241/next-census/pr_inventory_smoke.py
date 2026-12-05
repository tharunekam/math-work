"""Check overlapping creation seconds, multiple search windows and updated PRs."""
from pathlib import Path
import contextlib,gzip,io,json,tempfile
import pr_inventory as inv
rows=[{"number":i,"node_id":"PR_"+str(i),"created_at":"2026-12-01T00:00:"+("00" if i<=100 else "01")+"Z","updated_at":"2026-12-01T00:01:00Z","state":"open","closed_at":None,"merged_at":None,"author":"tester","title":"prove Erdős 1052" if i==1 else "other","body":inv.CANDIDATE if i==2 else ""} for i in range(1,104)]
def search(owner,phase,since,until,page,began,updated):
    selected=[x for x in rows if x["created_at"]>=since] if owner=="lefttosolve2" else []
    if phase=="merged":selected=[]
    if phase=="updated":selected=selected[-1:]
    return {"total_count":len(selected),"incomplete_results":False,"items":selected[100*(page-1):100*page]}
inv.search=search;inv.time.sleep=lambda _:None
with tempfile.TemporaryDirectory() as folder:
    inv.ROOT=Path(folder);inv.OUT=inv.ROOT/"state.json.gz"
    with contextlib.redirect_stdout(io.StringIO()):inv.main()
    state=json.loads(gzip.decompress(inv.OUT.read_bytes()))
    assert state["complete"] and len(state["scopes"])==6
    assert state["scopes"]["lefttosolve2-open"]["rows"]==103
    assert set(state["records"]["lefttosolve2"])==set(map(str,range(1,104)))
    assert state["records"]["lefttosolve2"]["1"][8] and state["records"]["lefttosolve2"]["2"][9]==[inv.CANDIDATE]
print("passed all six scopes, 103 distinct immutable PR identifiers, a 100-way timestamp tie and broad target reference extraction")
