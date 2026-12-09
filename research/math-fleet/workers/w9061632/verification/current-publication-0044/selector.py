"""Apply the pinned official publisher's group and prerequisite selectors."""
import collections
import datetime
import importlib.util
import json
from pathlib import Path
import sys


base = Path(__file__).resolve().parent
workspace = base.parents[2]
def read(path):
    return json.loads(path.read_bytes())


spec = importlib.util.spec_from_file_location("official",base/"oma_publish.py")
pub = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pub)
ready = read(base/"ready.json")
pins = read(base/"pins.json")
control = read(base/"control.json")
pr_states = read(base/"pull-states.json")
candidate_paths = {r["path"] for r in ready["files"]}
canonical = {k:v for tree in read(base/"directories.json") for k,v in tree["hits"].items()}
held = {k:ns for k,ns in read(base/"batch-holds.json")["files"].items() if any(
    pr_states[str(n)]["state"] == "open" and pr_states[str(n)]["base"]=="main" for n in ns)}
open_files = {}
for pr in read(workspace/"root-live/official26-physical.json")["pulls"]:
    state = pr_states[str(pr["number"])]
    if state["state"] == "open" and state["base"] == "main":
        assert pr["head"] == state["head"]
        for file in pr["files"]:
            open_files[file["path"]] = pr["number"]
groups = {p:g for field in ("paired_submissions","submission_groups") for g in ready.get(field,[]) for p in g}
signed = {}
public = {}
filings = read(base/"filings.json")
for answer in filings:
    target = signed if answer["view"]=="queue" else public
    target.update(answer["answer"]["earliest"])
reserved = {k for k,v in control["targets"].items() if pub.target_reserved(v)}
output = []
requested = []
approved = []
for entry in ready["files"]:
    p = entry["path"]
    actual = canonical.get(p)
    prereq = entry.get("prerequisite_path")
    rationale = None
    if actual == entry["blob"]:
        rationale = "exact upstream landing"
    elif p in signed:
        rationale = "signed by " + signed[p]["handle"]
    elif p in public:
        rationale = "earlier public filing"
    elif p in held or p in open_files:
        rationale = "existing open GitHub filing"
    elif Path(p).stem in reserved:
        rationale = "owner-reserved target"
    elif p=="proofs/Erdos853.erdos_853.parts.i.R1.H1.lean":
        rationale = "owner release held on W18 76f81e58"
    elif actual and not p.startswith("proofs/"):
        rationale = "incumbent reduction"
    if not rationale:
        row = dict(path=p)
        if prereq:
            row["prerequisite_path"] = prereq
        if p in groups:
            row["paired_paths"] = groups[p]
        requested.append(row)
    output.append(dict(path=p, canonical=actual, source=entry["blob"], prerequisite=prereq, actualParent=canonical.get(prereq),
        signed=signed.get(p), earlierPR=public.get(p), openPR=open_files.get(p), holds=held.get(p), reason=rationale))
staged = {r["path"] for r in requested}
unblocked = [r for r in requested if not pub.waiting_for_prerequisite(r,canonical,staged)]
selected = [r["path"] for r in pub.check_inputs(unblocked,canonical)]
unlimited = [r["path"] for r in pub.check_inputs(unblocked,canonical,limit=len(unblocked))]
for row in output:
    if not row["reason"]:
        if row["path"] in selected:
            row["reason"] = "selected by production check_inputs"
        elif row["path"] in unlimited:
            row["reason"] = "eligible after per-run limit"
        elif row["prerequisite"] not in canonical and row["prerequisite"] not in staged:
            row["reason"] = "prerequisite unavailable"
        else:
            row["reason"] = "requires complete submission group or earlier stage"
counts = collections.Counter(r["reason"] for r in output)
result = dict(scope="Current central archive, official market and open PR observations. Private scheduler cooldown/history and opted-in legacy handoffs are outside this reconstruction.",
    time=datetime.datetime.now(datetime.timezone.utc).isoformat(), **pins, control=control["control"], registered=len(output),
    completeDirectoryCounts={t["directory"]:t["amount"] for t in read(base/"directories.json")},
    priorityRequests=len(filings), observedLivePRs=sum(s["state"]=="open" and s["base"]=="main" for s in pr_states.values()),
    registeredSigned=len(set(signed)&candidate_paths),registeredPublic=len(set(public)&candidate_paths),
    counts=dict(counts), selected=selected, eligibleAfterPerRunBudget=unlimited, rows=output)
(base/"selection.json").write_text(json.dumps(result,indent=2)+"\n")
print(dict(result,rows=None),flush=True)
