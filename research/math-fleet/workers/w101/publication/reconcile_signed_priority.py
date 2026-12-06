"""Read the original signed state for the fleet's exact priority rows."""
import concurrent.futures, hashlib, json, pathlib, subprocess, time, urllib.parse
from datetime import datetime, timezone
base=pathlib.Path(__file__).resolve().parent
target=json.loads((base/"priority.json").read_bytes())
rows={r["seq"]:(p,r) for page in target["requests"] if page["endpoint"]=="queue" for p,r in page["response"]["earliest"].items() if r["handle"]=="tharunekam"}
seqs=sorted(rows)
spans=[]
for seq in seqs:
    if not spans or seq-spans[-1][0]>=80: spans.append([seq])
    else: spans[-1].append(seq)
def get(url):
    data=subprocess.check_output(["curl","--fail","--silent","--show-error","--location",
                                  "--retry","1","--max-time","24","https://lefttosolve.com"+url])
    return json.loads(data)
records={}
bulk={}
def page(ids):
    out=get("/api/receipts?"+urllib.parse.urlencode({"after":ids[0]-1,"limit":ids[-1]-ids[0]+1}))
    entries={}
    for r in out["receipts"]:
        if r["seq"] not in ids: continue
        line=r["line"];tag,seq,when,who,path,blob,sha,submission,sig,prev=line.split()
        if (tag!="r1" or int(seq)!=r["seq"] or who!="tharunekam" or rows[int(seq)][0]!=path
            or hashlib.sha256(line.encode()).hexdigest()!=r["entryHash"]):
            raise ValueError("signed ledger mismatch for "+seq)
        entries[r["seq"]]=dict(r,submission=submission,blob=blob,source_sha256=sha,parsed_path=path)
    if set(entries)!=set(ids): raise ValueError("incomplete ledger range: "+str(ids))
    return entries
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    for results in pool.map(page,spans):
        records.update(results)
ids=sorted({v["submission"] for v in records.values()})
def batch(ident):
    record=get("/api/submissions/"+ident)
    if record["id"]!=ident or record["handle"]!="tharunekam": raise ValueError("submission mismatch")
    return ident,record
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    bulk=dict(pool.map(batch,ids))
states={}
for seq,row in records.items():
    parent=bulk[row["submission"]]
    actual=next(x for x in parent["receipts"] if x["seq"]==seq)
    if (actual["gitBlob"]!=row["blob"] or actual["entryHash"]!=row["entryHash"]
            or actual["sha256"]!=row["source_sha256"] or actual["path"]!=row["parsed_path"]):
        raise ValueError("submission disagrees with ledger")
    states[seq]={"path":actual["path"],"blob":actual["gitBlob"],"seq":seq,"submission":parent["id"],
                 "parent_state":parent["state"],"file_state":actual.get("state"),"reason":actual.get("reason"),
                 "received_at":actual["receivedAt"],"entry_hash":actual["entryHash"]}
out={"at":datetime.now(timezone.utc).isoformat(),"range_requests":len(spans),"batch_requests":len(bulk),
     "states":sorted(states.values(),key=lambda x:x["seq"])}
(base/"all-own-signed-states.json").write_text(json.dumps(out,indent=2)+"\n")
(base/"all-own-signed-originals.json").write_text(json.dumps({"receipts":records,"batches":bulk},separators=(",",":"))+"\n")
from collections import Counter
print("All original signed records checked",len(states),len(spans),len(bulk),Counter(x["file_state"] for x in states.values()))
