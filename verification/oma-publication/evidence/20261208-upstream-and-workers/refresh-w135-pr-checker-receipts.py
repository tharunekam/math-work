"""Update only the two original W135 PR descriptions after their current-head checks passed."""
import json
import pathlib
import subprocess
import tempfile

BASE = pathlib.Path(__file__).resolve().parent
SPEC = json.loads((BASE / "w135-native-replays.json").read_text())
REPO = "lefttosolve2/open-math-agents"
WORK = "tharunekam/math-work"


def gh(*args):
    return json.loads(subprocess.check_output(["gh", "api", *args]))


for row in SPEC["pull_requests"]:
    n = row["pr"]
    job = gh("repos/" + WORK + "/actions/jobs/" + str(row["job"]))
    passed = any(s["name"] == "Run the unchanged checker separately for each submitted file"
                 and s["conclusion"] == "success" for s in job["steps"])
    if job["conclusion"] != "success" or not passed:
        raise RuntimeError("The recorded stock job did not pass")
    api = "repos/" + REPO + "/pulls/" + str(n)
    pr = gh(api)
    if pr["state"] != "open" or pr["head"]["sha"] != row["head"]:
        raise RuntimeError("Original PR changed: " + str(n))
    body = pr["body"]
    if row["new"] in body:
        print(str(n) + " already reflects the passing replay")
        continue
    if body.count(row["old"]) != 1:
        raise RuntimeError("Original wording changed: " + str(n))
    updated = body.replace(row["old"], row["new"])
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8") as f:
        f.write(updated)
        f.flush()
        subprocess.run(["gh","pr","edit",str(n),"--repo",REPO,"--body-file",f.name],check=True)
    if gh(api)["body"] != updated:
        raise RuntimeError("Body readback differs: " + str(n))
    print("Updated original PR " + str(n))
