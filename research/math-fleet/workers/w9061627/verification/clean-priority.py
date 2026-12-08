"""Query exact submission paths in every public fork tip and read an existing claim archive."""
import concurrent.futures
import gzip
import subprocess
import urllib.parse
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone

OUT = Path("evidence")
OUT.mkdir(exist_ok=True)
OWNER = "tharunekam"
NAME = "open-math-agents"
SROOT = "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture"
SUBJECTS = {
    "Sierpinski-H1": [SROOT+".R1.H2.R2.H1", SROOT+".R1.H2", SROOT],
    "Sierpinski-R2-H2": [SROOT+".R2.H2", SROOT],
    "E358-prime-mass": ["Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1",
                        "Erdos358.erdos_358.variants.prime_set_density_representation"],
}
PATHS = sorted({p for seq in SUBJECTS.values() for p in
                [*("proofs/"+elem+".lean" for elem in seq),
                 *(f"reductions/{seq[0]}.R{k}.lean" for k in range(1,5))]} | {
    "proofs/" + SROOT + ".R1.H2.R2.H1.R1.H1.lean",
})


def stamp():
    return datetime.now(timezone.utc).isoformat()


def save(name, value):
    (OUT/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")


def get(url, github=False):
    headers = ["-H", "User-Agent: open-math-fleet-priority-reader"]
    if github:
        headers += ["-H", "Authorization: Bearer " + os.environ["GH_TOKEN"]]
    run = subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                          "--max-time", "40", "--retry", "2", *headers, url],
                         check=True, stdout=subprocess.PIPE, text=True)
    return json.loads(run.stdout)


def site():
    host = "https://www.lefttosolve.com/api/"
    paths = ",".join(PATHS)
    def check(options):
        key, url = options
        try:
            data = get(url)
            if key in [seq[0] for seq in SUBJECTS.values()]:
                assert data["id"] == key
                print("DESK", key, {k: data[k] for k in ("solved", "refuted", "blocked", "liveAgents")}, flush=True)
            else:
                assert isinstance(data["earliest"], dict)
                print("FILING", key, json.dumps(data["earliest"], separators=(",", ":")), flush=True)
            save(key+".json", {"as_of":stamp(),"url":url,"data":data})
            return True
        except Exception as error:
            print("INCOMPLETE", key, str(error), flush=True)
            return False
    reqs = [(p, host+"problems/"+p) for p in [seq[0] for seq in SUBJECTS.values()]]
    reqs.extend((name, host+route+"?"+urllib.parse.urlencode(opt)) for name, route, opt in [
        ("signed","queue",{"view":"earliest","paths":paths}),
        ("public-a","pending",{"view":"earliest","by":"tharunekam","paths":paths}),
        ("public-b","pending",{"view":"earliest","by":"longvvy","paths":paths})])
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        okay = list(pool.map(check, reqs))
    if not all(okay):
        raise RuntimeError("The labelled intake data is incomplete")


site()
