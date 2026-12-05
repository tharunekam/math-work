"""Check source-specific predecessor runs before starting the shorter standalone certificate."""
import json
import os
import time
from urllib.request import Request, urlopen

ROOT = "https://api.github.com/repos/tharunekam/math-work/actions/runs/"
expected = {
    47471107238: "d262dcd3bdb2b581858f0fd14345c5d86cc69f66",
    47468739992: "93a8362b9f9545000e62a73930394782336f342a",
    47466344470: "2697583c7da9449684938a8250ddaa0be8777404",
    47467805479: "1509b4255599469b3b8990abb8dd53419880c760",
}

def conclusion(run, head):
    headers = {"User-Agent": "W40-exact-H1", "Accept": "application/vnd.github+json",
               "Authorization": "Bearer " + os.environ["GH_TOKEN"]}
    with urlopen(Request(ROOT+str(run),headers=headers),timeout=18) as response:
        record=json.load(response)
    if record["head_sha"]!=head or record["head_branch"]!="research/math-fleet/w40":
        raise ValueError("Unexpected predecessor revision")
    return record["conclusion"] if record["status"]=="completed" else None

def main():
    for _ in range(205):
        try:
            states=[conclusion(run,head) for run,head in expected.items()]
        except OSError:
            time.sleep(35)
            continue
        if "success" in states:
            trigger=False
            break
        if all(states):
            trigger=True
            break
        time.sleep(35)
    else:
        raise TimeoutError("Predecessor checker conclusions unavailable")
    print(dict(zip(expected,states)))
    with open(os.environ["GITHUB_OUTPUT"],"a") as out:
        print("trigger="+str(trigger).lower(),file=out)

if __name__=="__main__":
    main()
