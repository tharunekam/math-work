"""Read current upstream blobs and the two public filing-order indices at one snapshot."""
import argparse
import datetime
import json
import subprocess
import time
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen


def read_index(endpoint, params):
    url = "https://lefttosolve.com/api/" + endpoint + "?" + urlencode(params)
    for attempt in range(3):
        try:
            with urlopen(Request(url, headers={"Accept": "application/json",
                                               "User-Agent": "tharunekam-math-work-filing-audit"}),
                         timeout=35) as response:
                data = json.load(response)
            if not isinstance(data.get("earliest"), dict):
                raise ValueError("public index did not return an earliest map")
            return {"url": url, "data": data}
        except (ValueError, OSError) as error:
            if attempt == 2:
                raise
            time.sleep(3 * (attempt + 1))


def git(*args):
    return subprocess.check_output(["git", "-C", "upstream", *args], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    args = parser.parse_args()
    paths = json.loads(args.manifest.read_text())["priority_and_main_targets"]
    head = git("rev-parse", "HEAD")
    present = {}
    for line in git("ls-tree", "-r", head, "--", *paths).splitlines():
        entry, path = line.split("\t", 1)
        mode, kind, blob = entry.split()
        if kind != "blob":
            raise ValueError(f"unexpected upstream entry for {path}")
        present[path] = blob
    result = {"upstream_main": head, "main_blobs": {p: present.get(p) for p in paths}, "batches": []}
    for start in range(0, len(paths), 5):
        group = paths[start:start + 5]
        common = {"view": "earliest", "paths": ",".join(group)}
        signed = read_index("queue", common)
        if signed["data"].get("live") is not True or signed["data"].get("enabled") is not True:
            raise ValueError("signed priority index is unavailable")
        pending = read_index("pending", dict(common, by="tharunekam"))
        result["batches"].append({"paths": group, "signed_any_account": signed, "competing_prs": pending})
    result["completed_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    Path("priority-readback.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("BEGIN_PRIORITY_RECEIPT")
    print(json.dumps(result, separators=(",", ":")))
    print("END_PRIORITY_RECEIPT")


if __name__ == "__main__":
    main()
