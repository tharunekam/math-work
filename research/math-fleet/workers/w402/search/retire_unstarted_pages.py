"""Retire the exact object-free W402 run only while all five replacement checks are enrolled."""
import json
import subprocess

REPO = "tharunekam/math-work"
OLD = (47601049892, "c70b461feef1ee32d853496a42f327ce75a5d3da")
NEW = (47602631475, "3b4f4d458dbc5034926863068fc7f13f451d1324")


def read(run, endpoint=""):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{REPO}/actions/runs/{run}" + endpoint],
                                             timeout=30))


def main():
    receipt = {"previous": OLD[0], "replacement": NEW[0], "cancel_requested": False}
    for run, head in (OLD,NEW):
        result = read(run)
        if (result["head_sha"] != head or result["head_branch"] != "research/math-fleet/w402" or
                result["path"] != ".github/workflows/w402-explicit-pages.yml"):
            raise ValueError("run identity changed")
    current = read(OLD[0])
    later = read(NEW[0])
    jobs = read(OLD[0],"/jobs")["jobs"]
    if (current["status"] == "queued" and len(jobs) == 5 and all(j["status"] == "queued" for j in jobs) and
            (later["status"] in ("queued","in_progress") or later["conclusion"] == "success")):
        cmd = ["gh","api","--method","POST",f"repos/{REPO}/actions/runs/{OLD[0]}/cancel"]
        p = subprocess.run(cmd,capture_output=True,timeout=45)
        receipt["return_code"] = p.returncode
        receipt["cancel_requested"] = True
        receipt["after"] = read(OLD[0])["status"]
    receipt["previous_status_at_guard"] = current["status"]
    receipt["replacement_status_at_guard"] = later["status"]
    print("W402_PAGE_CUSTODY " + json.dumps(receipt,sort_keys=True),flush=True)


if __name__ == "__main__":
    main()
