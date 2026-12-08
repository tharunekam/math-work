"""Read first-party desks, signed arrival order and both public PR views for registered children."""
import json
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

SUBJECTS = [
    "Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H1",
    "Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2",
    "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1",
    "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2",
    "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3",
    "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4"
]
HOST = "https://www.lefttosolve.com/api/"
OUT = Path("cash-child-eligibility")
OUT.mkdir(exist_ok=True)

def read(label, route):
    with urllib.request.urlopen(urllib.request.Request(HOST + route, headers={"User-Agent":"exact-math-publication-intake/1.0"}), timeout=50) as resp:
        obj = json.load(resp)
    now = datetime.now(timezone.utc).isoformat()
    (OUT / (label + ".json")).write_text(json.dumps({"at":now,"route":route,"data":obj}, indent=2)+"\n", encoding="utf-8")
    return obj

def check(todo):
    subject, number = todo
    desk = read("desk-" + str(number), "problems/" + subject)
    assert desk["id"] == subject
    fields = {k:desk.get(k) for k in ("solved","refuted","blocked","liveAgents","prize","status")}
    print("DESK", subject, json.dumps(fields,separators=(",",":")), flush=True)
    paths = ["proofs/"+subject+".lean", *["reductions/"+subject+".R"+str(i)+".lean" for i in range(1,5)]]
    for kind, actor in [("queue",None),("pending","tharunekam"),("pending","longvvy")]:
        query = {"view":"earliest","paths":",".join(paths)}
        if actor:
            query["by"] = actor
        obj = read(f"{number}-{kind}-{actor or 'all'}", kind+"?"+urllib.parse.urlencode(query))
        assert isinstance(obj["earliest"],dict) and set(obj["earliest"]) <= set(paths)
        if kind == "queue":
            assert obj.get("enabled") is True and obj.get("live") is True
        print("FILING",subject,kind,actor,json.dumps(obj.get("earliest"),separators=(",",":")),obj.get("asOf"),flush=True)

with ThreadPoolExecutor(max_workers=2) as executor:
    list(executor.map(check, zip(SUBJECTS, range(1,1+len(SUBJECTS)))))
