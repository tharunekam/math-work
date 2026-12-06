"""Retire superseded queued W402 checks after verifying their exact revisions."""
import json
import os
from pathlib import Path
import subprocess
import time

SPECIFICATIONS = [
    {
        "id": 47571496866,
        "head": "b406d33e9fb80ac5d165c0dd70294e0075e50a8f",
        "path": ".github/workflows/w402-graph-helpers.yml",
        "replacement": 47581557294,
        "replacement_head": "dc215a4e332beaa649013e4d49ca10f51cd01646"
    },
    {
        "id": 47578918309,
        "head": "b2d9df40b145c8f709dbeb02e74b618fa87123fd",
        "path": ".github/workflows/w402-graph-helpers.yml",
        "replacement": 47581557294,
        "replacement_head": "dc215a4e332beaa649013e4d49ca10f51cd01646"
    },
    {
        "id": 47580189321,
        "head": "9719bfced2e5ecea7368422d0d8d6781480724f2",
        "path": ".github/workflows/w402-graph-helpers.yml",
        "replacement": 47581557294,
        "replacement_head": "dc215a4e332beaa649013e4d49ca10f51cd01646"
    },
    {
        "id": 47573927066,
        "head": "005b5b091ff3cfaf07289bd3f198f85f9f723be2",
        "path": ".github/workflows/w402-masked-seven.yml",
        "replacement": 47580189211,
        "replacement_head": "9719bfced2e5ecea7368422d0d8d6781480724f2"
    },
    {
        "id": 47573274678,
        "head": "669fb874acfd43b0215ed626c9ffef1b1be4e1e1",
        "path": ".github/workflows/w402-masked-seven.yml",
        "replacement": 47580189211,
        "replacement_head": "9719bfced2e5ecea7368422d0d8d6781480724f2"
    },
    {
        "id": 47585253730,
        "head": "91b0bb72d4ca21194817c426c9fdb876bc91b8b4",
        "path": ".github/workflows/w402-paired-nine-windows2022.yml",
        "replacement": 47581557271,
        "replacement_head": "dc215a4e332beaa649013e4d49ca10f51cd01646",
        "replacement_path": ".github/workflows/w402-paired-nine-windows.yml",
        "require_success": True
    },
    {
        "id": 47588910515,
        "head": "98ecf441ea3f343b0c7cee61230fa52833279988",
        "path": ".github/workflows/w402-paired-nine-darwin.yml",
        "replacement": 47581557271,
        "replacement_head": "dc215a4e332beaa649013e4d49ca10f51cd01646",
        "replacement_path": ".github/workflows/w402-paired-nine-windows.yml",
        "require_success": True
    }
]


def api(path, method="GET"):
    result = subprocess.run(["gh","api","--method",method,
        "repos/tharunekam/math-work/" + path],
        check=True,capture_output=True,text=True,timeout=45)
    return json.loads(result.stdout) if result.stdout.strip() else {}


def matches(run, source, path):
    return (run.get("head_branch") == "research/math-fleet/w402"
        and run.get("head_sha") == source
        and run.get("path") == path
        and run.get("event") == "push")


def main():
    if (os.environ.get("GITHUB_REPOSITORY") != "tharunekam/math-work"
        or os.environ.get("GITHUB_REF") != "refs/heads/research/math-fleet/w402"):
        raise ValueError("unexpected repository or worker branch")
    receipts = Path("replay/receipts")
    receipts.mkdir(parents=True,exist_ok=True)
    observations = []
    replacements = {}
    for entry in SPECIFICATIONS:
        observed = {"run":entry["id"],"expected_source":entry["head"],
            "replacement":entry["replacement"]}
        try:
            replacement_id = entry["replacement"]
            if replacement_id not in replacements:
                replacements[replacement_id] = api("actions/runs/" + str(replacement_id))
            newer = replacements[replacement_id]
            eligible = (matches(newer,entry["replacement_head"],entry.get("replacement_path",entry["path"]))
                and (newer["status"] in {"queued","pending","in_progress"}
                    or newer.get("conclusion") == "success"))
            if entry.get("require_success",False):
                eligible = eligible and newer.get("conclusion") == "success"
            current = api("actions/runs/" + str(entry["id"]))
            observed["before"] = {"status":current["status"],
                "conclusion":current.get("conclusion"),"head":current["head_sha"]}
            if (eligible and matches(current,entry["head"],entry["path"])
                and current["status"] in {"queued","pending"}):
                api("actions/runs/" + str(entry["id"]) + "/cancel","POST")
                observed["cancel_requested"] = True
                for _ in range(5):
                    current = api("actions/runs/" + str(entry["id"]))
                    if current["status"] == "completed":
                        break
                    time.sleep(1)
                observed["after"] = {"status":current["status"],
                    "conclusion":current.get("conclusion")}
            else:
                observed["cancel_requested"] = False
        except Exception as error:
            observed["error"] = str(error)
        observations.append(observed)
        print("W402_SUPERSEDED " + json.dumps(observed,sort_keys=True),flush=True)
    (receipts / "superseded-checks.json").write_bytes(
        (json.dumps(observations,indent=2,sort_keys=True) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
