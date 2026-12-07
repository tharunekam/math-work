"""Reproduce the observed protected transfers using the unmodified, pinned fleet planner."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

def git(*args):
    return subprocess.check_output(["git", *args])

root = Path(__file__).resolve().parent
files = ["g3-reacquire.json", "g3-kernel-checkpoint.json", "g3-four-site-checkpoint.json", "g3-complete-catalogues-checkpoint.json", "g3-sharp84-checkpoint.json"]
reports = []
for name in files:
    receipt = json.loads((root / name).read_bytes())
    commits = {receipt[k] for k in ["planner_head", "before", "after", "legacy_head"]}
    git("fetch","--quiet","--no-tags","--depth=1","origin",*sorted(commits))
    source = git("show", receipt["planner_head"]+":tools/agent_claims.py")
    namespace = {"__name__":"verified_original_planner"}
    exec(compile(source,"tools/agent_claims.py","exec"),namespace)
    assert namespace["git_blob"](source) == receipt["planner_blob"]
    path = ":research/agent-operations/CONTROL.json"
    old = git("show",receipt["before"]+path)
    legacy = git("show",receipt["legacy_head"]+":research/math-fleet/CONTROL.json")
    actual = git("show",receipt["after"]+path)
    plan = namespace["plan"](old,receipt["action"],receipt["before"],receipt["prior_blob"],
        legacy_raw=legacy,legacy_head=receipt["legacy_head"],legacy_blob=receipt["legacy_blob"])
    assert plan["changed"] and plan["status"] == receipt["operation"]
    assert plan["content"].encode() == actual and plan["generation"] == 3
    assert plan["new_blob"] == receipt["new_blob"] == namespace["git_blob"](actual)
    assert hashlib.sha256(actual).hexdigest() == receipt["sha256"]
    assert plan["revision"] == receipt["revision"] and len(actual) == receipt["bytes"]
    reports.append({"operation":plan["status"],"new_blob":plan["new_blob"],"revision":plan["revision"],
                    "generation":plan["generation"],"expires_at":plan["expires_at"],"bytes":len(actual)})
print(json.dumps({"python":sys.version,"operations":reports},indent=2,sort_keys=True))
