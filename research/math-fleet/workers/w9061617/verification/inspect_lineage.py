"""Inspect the complete current analytic family and the signed Mordell receipt."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys
from urllib.parse import urlencode
from urllib.request import Request, urlopen

sys.stdout.reconfigure(encoding="utf-8")
sys.stderr.reconfigure(encoding="utf-8")

canonical = Path("upstream")
out = Path("evidence")
out.mkdir(exist_ok=True)
def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args]).decode().strip()

def get(url):
    with urlopen(Request(url, headers={"User-Agent":"math-fleet-research"}), timeout=35) as res:
        return json.load(res)

def save(name, content):
    (out/name).write_text(json.dumps(content, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")

family = "Erdos687.erdos_687.parts.iii.R3.H1"
targets = {}
for f in sorted((canonical/"reductions").glob(family+"*.lean")):
    source = f.read_text(encoding="utf-8")
    hypotheses = re.findall(r"(?ms)^def (H\d+)\s*:\s*Prop\s*:=\s*(.*?)(?=^\s*/--|^def H\d+|^theorem |^lemma |^end |\Z)",source)
    for label, statement in hypotheses:
        step = f.stem+"."+label
        path = "proofs/"+step+".lean"
        targets[path] = dict(parent=f.as_posix(),parent_blob=git("hash-object", str(f.resolve())),
                             statement=statement.strip(), proof_blob=git("ls-tree","HEAD","--",path) or None)
save("analytic-family.json", {"canonical":git("rev-parse","HEAD"),"targets":targets})

mordell = "proofs/oeis-a075788.R1.H3.R1.H2.lean"
receipt = "613be19a2578bc5b0387a10e"
api = "https://lefttosolve.com/api/"
requests = {"signed":api+"submissions/"+receipt,"mordell_desk":api+"problems/oeis-a075788.R1.H3.R1.H2"}
ids = list(targets)+[mordell,"reductions/"+family+".R1.H1.R2.lean"]
for i in range(0,len(ids),12):
    subset=",".join(ids[i:i+12])
    for key,kind,owner in [("signed_path","queue",None),("ecosystem_pending","pending","lefttosolve2"),("owner_pending","pending","tharunekam")]:
        params={"view":"earliest","paths":subset}
        if owner: params["by"]=owner
        requests[key+str(i)] = api+kind+"?"+urlencode(params)
def inspect(item):
    key,url=item
    try:return key,get(url)
    except Exception as exc:return key,{"request_error":str(exc)}
with ThreadPoolExecutor(3) as pool:
    values = dict(pool.map(inspect,requests.items()))
stamp = datetime.now(timezone.utc).isoformat()
save("signed-and-pending.json",{"time":stamp,"canonical":git("rev-parse","HEAD"),"mordell_tree_entry":git("ls-tree","HEAD","--",mordell) or None,"views":values})
signed=values["signed"]
row=next((x for x in signed.get("receipts",[]) if x.get("seq")==64043),None)
tree_entry = git("ls-tree", "HEAD", "--", mordell)
canonical_blob = tree_entry.split()[2] if tree_entry else None
if row is None:
    raise RuntimeError("Signed sequence 64043 is absent from the returned submission: "
                       + json.dumps(signed, ensure_ascii=True)[:500])
expected = "349c3a6e06fb6adca20d0a4753ac00104240dd35"
if row.get("gitBlob") != expected or not row.get("state"):
    raise ValueError("The signed Mordell receipt does not match its immutable proof")
check = {
    "checked_at": stamp,
    "sequence": row["seq"],
    "submission_id": receipt,
    "signed_state": row["state"],
    "expected_blob": expected,
    "canonical_head": git("rev-parse", "HEAD"),
    "canonical_path": mordell,
    "canonical_blob": canonical_blob,
    "same_proof_on_main": canonical_blob == expected,
}
save("mordell-64043.json", check)
print("MORDELL_RECEIPT", json.dumps(check, ensure_ascii=True), flush=True)
print("Canonical:",git("rev-parse","HEAD"))
for path,data in targets.items():
    print(path,"present" if data["proof_blob"] else "absent",data["statement"].replace("\n"," ")[:210])
