"""Report the original complete fork baseline and current official priority for both Sierpiński branches."""
import concurrent.futures
import json
from pathlib import Path
import urllib.parse
import urllib.request
from datetime import datetime, timezone

base = "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture"
original = base + ".R1.H2.R2.H1"
fresh = base + ".R2.H2"
paths = sorted({
    "proofs/" + base + ".lean",
    *("proofs/" + target + ".lean" for target in [original, fresh]),
    *(f"reductions/{target}.R{i}.lean" for target in [original, fresh] for i in range(1, 5)),
    "proofs/Erdos39.erdos_39.R3.H1.lean",
})
out = Path("site-results")
out.mkdir(exist_ok=True)
host = "https://www.lefttosolve.com/api/"
queries = [(target, "problems/" + target, {}) for target in [original, fresh]]
for tag, endpoint, extra in [("signed", "queue", {}), ("pending-a", "pending", {"by":"tharunekam"}),
                             ("pending-b", "pending", {"by":"longvvy"})]:
    queries.append((tag, endpoint, {"paths": ",".join(paths), "view": "earliest", **extra}))

def read_query(item):
    label, path, query = item
    url = host + path + ("?" + urllib.parse.urlencode(query) if query else "")
    req = urllib.request.Request(url, headers={"User-Agent": "math-fleet-exact-intake"})
    with urllib.request.urlopen(req, timeout=60) as response:
        value = json.load(response)
    stamp = datetime.now(timezone.utc).isoformat()
    if query:
        assert isinstance(value["earliest"], dict)
        print("EXACT_QUEUE", stamp, label, json.dumps(value["earliest"], separators=(",", ":")), flush=True)
    else:
        assert value["id"] == label
        print("EXACT_DESK", stamp, label, json.dumps({key:value[key] for key in ["solved","refuted","blocked","liveAgents"]}), flush=True)
    (out / (label + ".json")).write_text(json.dumps({"received":stamp, "url":url, "data":value}, ensure_ascii=True), encoding="utf8")

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(read_query, queries))
if Path("previous").is_dir():
    earlier = json.loads(next(Path("previous").rglob("complete-fork-census.json")).read_text(encoding="utf8"))
    current = json.loads(Path("research/math-fleet/workers/w9061624/research/sier-r2-h2-fork-progress-1425.json").read_text(encoding="utf8"))["branches"]
    before = earlier["fresh_refs"]
    assert len(before) == 301 and set(before.values()) <= earlier["complete_tree_queries"].keys()
    diff = {name: [before.get(name), current.get(name)] for name in sorted(before.keys() | current.keys())
            if before.get(name) != current.get(name)}
    print("HISTORICAL_BRANCH_DELTA", len(before), len(current), json.dumps(diff, separators=(",", ":")), flush=True)
    print("HISTORICAL_FULL_REFS", json.dumps(before, separators=(",", ":")), flush=True)
    (out / "historical-fork-refs.json").write_text(json.dumps(before, indent=2), encoding="utf8")
