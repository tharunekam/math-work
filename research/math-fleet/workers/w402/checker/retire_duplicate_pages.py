"""Cancel one identical, entirely queued replay while its original five cases remain live."""
import base64
import hashlib
import json
import subprocess


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + path], timeout=30))


def source(head):
    path = "research/math-fleet/workers/w402/search/check_explicit_pages.py"
    record = api("contents/" + path + "?ref=" + head)
    return base64.b64decode(record["content"])


def main():
    original, duplicate = 47602631475, 47609270969
    data = [(run, api("actions/runs/" + str(run)), api("actions/runs/" + str(run) + "/jobs")["jobs"])
            for run in (original, duplicate)]
    expected_path = ".github/workflows/w402-explicit-pages.yml"
    heads = ["3b4f4d458dbc5034926863068fc7f13f451d1324", "4555bee14b791e9d6fb483f555747b8db1c7d2bb"]
    for (_, run, _jobs), head in zip(data, heads):
        if (run["head_sha"] != head or run["path"] != expected_path or
                run["head_branch"] != "research/math-fleet/w402"):
            raise ValueError("unexpected graph run identity")
    if data[1][1]["status"] != "queued":
        return
    expected_jobs = {f"kernel ({distance})" for distance in range(2, 7)}
    for _, _, jobs in data:
        names = [job["name"] for job in jobs]
        if (len(names) != len(set(names)) or set(names) not in
                (expected_jobs, expected_jobs | {"finish"})):
            raise ValueError("unexpected distance or final-import jobs")
    if any(j["status"] != "queued" for j in data[1][2]):
        return
    if any(j["status"] == "completed" and j["conclusion"] != "success" for j in data[0][2]):
        return
    old, new = (source(head) for head in heads)
    if hashlib.sha256(old).hexdigest() != "485edd63d4d2232d47cf392d589a5969bdda328bfed53aa34a4f2e4a8f48c346" or hashlib.sha256(new).hexdigest() != "9f8dc5a915af38590d48eeb98111cc9d08df0556d672395de181aebf52592c5d":
        raise ValueError("unexpected default page checker")
    signature = "def split_pages(source, distance, target):\n    namespace = f\"Erdos64BoundedCycles.LocalDistance{distance}\"\n    prefix = f\"ExplicitD{distance}\"".encode()
    optional = "def split_pages(source, distance, target, *, namespace=None, prefix=None):\n    if namespace is None:\n        namespace = f\"Erdos64BoundedCycles.LocalDistance{distance}\"\n    if prefix is None:\n        prefix = f\"ExplicitD{distance}\"".encode()
    if old.count(signature) != 1 or old.replace(signature, optional) != new:
        raise ValueError("the original default case program has changed")
    recent = api("actions/runs/" + str(duplicate) + "/jobs")["jobs"]
    if ({j["name"] for j in recent} == {j["name"] for j in data[1][2]}
            and all(j["status"] == "queued" for j in recent)):
        subprocess.run(["gh","api","--method","POST",f"repos/tharunekam/math-work/actions/runs/{duplicate}/cancel"],
                       timeout=45, check=False)


if __name__ == "__main__":
    main()
