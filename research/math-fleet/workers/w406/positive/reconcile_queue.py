"""Move only this worker's three positively identified, still-queued native jobs."""
import json
import os
import subprocess
import time

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w406"
WORKFLOW = 442186567
OWNED = [
    ("reflection", 47557773133, 145791846966, "check", "9259e20dd4327bcdd2793937425c92fae2c068cf"),
    ("onestep", 47559387023, 145796874204, "check", "0c972d302e50b6fc619fb471a6c80618107508b4"),
    ("forest", 47562394059, 145806418073, "forest", "1e0e43d4ee42e0fa16fbc16ca0f22967bddff438"),
]

def api(path):
    return json.loads(subprocess.check_output(["gh", "api", path], text=True))

def move(entry):
    mode, run, job, name, revision = entry
    route = f"repos/{REPO}/actions/runs/{run}"
    original = api(route)
    if (original["repository"]["full_name"], original["head_branch"], original["workflow_id"], original["head_sha"]) != (REPO, BRANCH, WORKFLOW, revision):
        raise ValueError(f"identity mismatch on {mode} predecessor")
    def state():
        matches = [j for j in api(route + "/jobs")["jobs"] if j["id"] == job and j["name"] == name]
        if len(matches) != 1:
            raise ValueError(f"missing exact {mode} job")
        return matches[0]["status"], matches[0]["conclusion"]
    before = state()
    if before == ("queued", None) and state() == before:
        subprocess.run(["gh", "api", "--method", "POST", route + "/cancel"],
                       text=True, capture_output=True, check=False)
        for _ in range(18):
            after = state()
            if after[0] != "queued":
                break
            time.sleep(3)
    after = state()
    print(mode, run, before, after, flush=True)
    if after == ("completed", "cancelled"):
        return True
    if after[0] == "in_progress" or after == ("completed", "success"):
        return False
    if after[0] == "queued":
        # The original remains the sole owner of this computation.
        return False
    raise ValueError(f"{mode} needs a fresh diagnosis: {after}")

def main():
    if os.environ.get("GITHUB_REPOSITORY") != REPO or os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise ValueError("wrong repository or branch")
    selected = {entry[0]: move(entry) for entry in OWNED}
    modes = [n for n in ("reflection", "onestep") if selected[n]]
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        print("modes=" + json.dumps(modes), file=f)
        print("canonical=" + str(bool(modes)).lower(), file=f)
        print("forest=" + str(selected["forest"]).lower(), file=f)

if __name__ == "__main__":
    main()
