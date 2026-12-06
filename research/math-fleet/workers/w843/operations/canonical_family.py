"""Inventory canonical Jacobsthal reductions and reconcile the verified W241 signed packet."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from urllib.parse import urlencode
import hashlib
import json
import re
import subprocess

ROOT=Path("canonical")
RESULT=Path("results")
RESULT.mkdir(exist_ok=True)
W241="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1"
GROUP=["reductions/"+W241+".lean"]+["proofs/"+W241+".H"+str(i)+".lean" for i in range(1,5)]
SIGNED = {
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.lean": (43098, "1771c1d20078cb88a63d693afe0af518a74be9dc",
        "f18785b40227179c83d89e415e21a53ba03d8fb745d1a759f8f7437074cbc487"),
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.lean": (43099, "0fda006c37af70cc96cb890e7f39b4b1ce45525a",
        "2c3a000a59b9449e1976af91aa4730b75a828e1d9ed4bb00da5bf39b54975f22"),
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H3.lean": (43100, "13fb1f27017fdb0483d4ddc011bd0aaa0f560641",
        "055b946d7683df21f39727fd8981c734e7470727df44a8aea4b8cd078373579e"),
    "proofs/Erdos64.erdos_64.R4.H1.R1.H1.R1.H1.lean": (43101, "2745b3db942582a735056c3becf01ca8dd119faf",
        "7b250e8625be9c1c7944151220f7e6f6f32be26a4171fbccaa6f67ae10ac13a3"),
    "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean": (43102, "3bf3c5790b884f280845617d5ad9b5bdeda866be",
        "6405a2f55bd6905d9752090ce7a16b11fb419262f0363bcc54cbf52f7a8cb0f4"),
    "reductions/Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.lean": (43103, "e97401a9336e5597f5019c480df063656139e0d8",
        "c3ad958a40a8ba4b17a0515c1be6806eb5eb981475a10929b7c7e349935fa360"),
}
TARGET="Erdos687.erdos_687.parts.iii.R5.H2.R1.H1"
FAMILIES=("Erdos687.erdos_687.parts.iii","Erdos687.erdos_687.parts.ii.","Erdos970.erdos_970")


def stamp():
    return datetime.now(timezone.utc).isoformat()


def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args],text=True).strip()


def save(name,data):
    (RESULT/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")


def log_summary(value):
    if isinstance(value, str) and len(value) > 512:
        return {"characters": len(value), "sha256": hashlib.sha256(value.encode()).hexdigest()}
    if isinstance(value, dict):
        return {key: log_summary(item) for key, item in value.items()}
    if isinstance(value, list):
        return {"count": len(value), "first": [log_summary(item) for item in value[:12]]}
    return value



W241_FORK_BRANCH = "batch/w241-erdos107-h2-four-cases-f6763310"
W241_FORK_HEAD = "7da992b1c887818451efff461aba79dbe9b75dfe"
W241_FORK_TREE = "b791eaefc53c7872783357d143e54813582cb0c4"
W241_FORK_BASE = "f67633102b0cb67f3eddd399075348ff0ff6efe7"
W241_PREREQUISITE = "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean"
W241_PREREQUISITE_BLOB = "f67bebbb89b4de94b4caa68a1aabf0163098b3e3"
W241_FILES = {
    "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean": ("3bf3c5790b884f280845617d5ad9b5bdeda866be", "6405a2f55bd6905d9752090ce7a16b11fb419262f0363bcc54cbf52f7a8cb0f4", 5569),
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.lean": ("1771c1d20078cb88a63d693afe0af518a74be9dc", "f18785b40227179c83d89e415e21a53ba03d8fb745d1a759f8f7437074cbc487", 501217),
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.lean": ("0fda006c37af70cc96cb890e7f39b4b1ce45525a", "2c3a000a59b9449e1976af91aa4730b75a828e1d9ed4bb00da5bf39b54975f22", 494913),
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.lean": ("fed6ec4d7afab3c0ef0ea9ebbbdc15de60c1f9c6", "be51e04fdb4b627a0e860688ce9f24b45fdd66e5de47519b8b0eeb816538204b", 490915),
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H4.lean": ("6b615d2610f2c26e03503149d36e00ae338eada5", "494cf5b78914844d63f8d9c5848db1d08b7ba49cb84ce79d9d31901f14cd1991", 386629),
}


def fork_delivery(canonical, canonical_files):
    remote = "https://github.com/tharunekam/open-math-agents.git"
    ref = "refs/heads/" + W241_FORK_BRANCH
    head = subprocess.check_output(["git", "ls-remote", remote, ref], text=True, timeout=80).split()
    if head != [W241_FORK_HEAD, ref]:
        raise ValueError("verified fork ref moved or disappeared")
    subprocess.run(["git", "-C", str(ROOT), "fetch", "--depth=2", "--filter=blob:none",
                    remote, ref], check=True, timeout=180)
    if git("rev-parse", "FETCH_HEAD") != W241_FORK_HEAD or git("rev-parse", "FETCH_HEAD^{tree}") != W241_FORK_TREE:
        raise ValueError("live fork head or tree differs")
    if git("show", "-s", "--format=%P", "FETCH_HEAD") != W241_FORK_BASE:
        raise ValueError("live fork base differs")
    if set(git("diff", "--name-only", W241_FORK_BASE, W241_FORK_HEAD).splitlines()) != set(W241_FILES):
        raise ValueError("fork diff is not the exact five-file packet")
    rows = {}
    for path, (blob, digest, size) in W241_FILES.items():
        if git("rev-parse", W241_FORK_HEAD + ":" + path) != blob:
            raise ValueError("fork tree points to a different source: " + path)
        raw_url = "https://raw.githubusercontent.com/tharunekam/open-math-agents/" + W241_FORK_HEAD + "/" + path
        raw = subprocess.check_output(["curl", "-fsSL", "--max-time", "40", "--retry", "1", raw_url], timeout=100)
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if (actual, hashlib.sha256(raw).hexdigest(), len(raw)) != (blob, digest, size):
            raise ValueError("verified fork source differs: " + path)
        rows[path] = {"fork_blob": blob, "sha256": digest, "bytes": size, "canonical_blob": canonical_files.get(path)}
    parent = git("rev-parse", canonical + ":" + W241_PREREQUISITE)
    if parent != W241_PREREQUISITE_BLOB:
        raise ValueError("prerequisite is no longer canonical")
    query = urlencode({"state": "all", "head": "tharunekam:" + W241_FORK_BRANCH, "per_page": 100})
    url = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls?" + query
    response = subprocess.run(["curl", "-fsSL", "--max-time", "45", url], capture_output=True)
    requests = json.loads(response.stdout) if response.returncode == 0 else None
    if requests is not None and not isinstance(requests, list):
        raise ValueError("invalid PR result")
    return {"observed": stamp(), "canonical": canonical, "prior_prerequisite": parent,
            "fork_base": W241_FORK_BASE, "fork_head": W241_FORK_HEAD, "fork_tree": W241_FORK_TREE,
            "files": rows, "exact_head_prs": None if requests is None else [
                {"number": p["number"], "state": p["state"], "merged_at": p["merged_at"]} for p in requests],
            "pull_request_curl_exit": response.returncode,
            "signed_parent_on_canonical": rows[GROUP[0]]["canonical_blob"] == W241_FILES[GROUP[0]][0]}


def main():
    subprocess.run(["git","clone","--depth=1","--single-branch","--branch","main","--filter=blob:none",
        "--no-checkout","https://github.com/lefttosolve2/open-math-agents.git",str(ROOT)],check=True,timeout=240)
    head=git("rev-parse","HEAD")
    entries={}
    for directory in ("proofs","reductions"):
        for line in git("ls-tree","HEAD:"+directory).splitlines():
            meta,name=line.split("\t",1)
            if not name.endswith(".lean"):continue
            if name.startswith(FAMILIES) or name in ("Erdos687.erdos_687.parts.ii.lean","Erdos687.erdos_687.variants.iwaniec.lean") or directory+"/"+name in GROUP or directory+"/"+name in SIGNED:
                entries[directory+"/"+name]=meta.split()[-1]
    specs=[p for p in entries if p.startswith("reductions/") and (p.split("/")[-1].startswith(FAMILIES))]
    if not specs:raise ValueError("canonical reduction directory is unexpectedly empty")
    subprocess.run(["git","-C",str(ROOT),"sparse-checkout","set","--no-cone","--stdin"],
        input="".join("/"+p+"\n" for p in specs),text=True,check=True,timeout=240)
    subprocess.run(["git","-C",str(ROOT),"checkout","--detach",head],check=True,timeout=420)
    declarations={}
    for path in specs:
        data=(ROOT/path).read_bytes()
        if hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()!=entries[path]:
            raise ValueError("wrong Git object "+path)
        body=data.decode()
        for match in re.finditer(r"^(?:noncomputable\s+)?(?:def|abbrev) (H[1-9]\d*)\s*:\s*Prop\s*:=",body,re.M):
            tail=body[match.end():]
            last=re.search(r"^\s*?(?:/[-*]|--|(?:private\s+)?(?:def|abbrev|lemma|theorem|end|namespace)\s)",tail,re.M)
            typ=tail[:last.start() if last else len(tail)].strip()
            step=Path(path).stem+"."+match[1]
            declarations[step]={"reduction":path,"blob":entries[path],"type":typ,
                "canonical_proof":entries.get("proofs/"+step+".lean"),
                "child_reductions":[r for r in specs if re.fullmatch(r"reductions/"+re.escape(step)+r"\.R\d+\.lean",r)]}
    save("canonical-family.json",{"observed":stamp(),"canonical":head,"files":entries,"registered_steps":declarations})
    print("canonical",head,"family files",len(entries),"registered hypotheses",len(declarations),flush=True)
    open_family = sorted(step for step, row in declarations.items()
        if step.startswith("Erdos687.erdos_687.parts.iii.") and row["canonical_proof"] is None)
    analytic_target = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
    analytic_parent = declarations.get(analytic_target)
    if analytic_parent is None:
        raise ValueError("registered five-eighths target is absent from the canonical family")
    analytic_paths = ["proofs/" + analytic_target + ".lean"] + [
        "reductions/" + analytic_target + ".R" + str(index) + ".lean" for index in range(1, 5)]
    analytic_paths.extend([
        "reductions/Erdos687.erdos_687.parts.iii.R4.H2.R1.lean",
        "reductions/Erdos687.erdos_687.parts.iii.R6.lean",
    ])
    paths = list(dict.fromkeys(GROUP + list(SIGNED) + analytic_paths + ["proofs/" + TARGET + ".lean", "reductions/" + TARGET + ".R1.lean"]
        + ["proofs/" + step + ".lean" for step in open_family]
        + ["reductions/Erdos687.erdos_687.parts.iii.R3.H2.R2.H2.R" + str(i) + ".lean" for i in range(1, 6)]))
    print("FAMILY_PATHS_BEGIN", flush=True)
    print(json.dumps({"canonical": head, "files": entries,
        "registered_steps": {step: {"source": row["blob"], "canonical_proof": row["canonical_proof"],
        "child_reductions": row["child_reductions"]} for step, row in declarations.items()}}, sort_keys=True), flush=True)
    print("FAMILY_PATHS_END", flush=True)
    pending={}
    def fetch(row):
        kind,author=row
        params={"view":"earliest","paths":",".join(paths)}
        if author:params["by"]=author
        url="https://www.lefttosolve.com/api/"+kind+"?"+urlencode(params)
        p=subprocess.run(["curl","-fsSL","--max-time","35","--retry","1",url],capture_output=True)
        if p.returncode:return [kind,author,{"curl_exit":p.returncode}]
        data=json.loads(p.stdout)
        if not isinstance(data.get("earliest"),dict):raise ValueError("invalid publication path response")
        return [kind,author,data]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for kind,author,data in pool.map(fetch,[("queue",""),("pending",""),("pending","tharunekam"),("pending","lefttosolve2")]):
            pending[kind+(":"+author if author else "")]=data
    analytic_positions = {}
    for kind, index in pending.items():
        if "earliest" in index:
            analytic_positions[kind] = {
                "path_states": {path: index["earliest"].get(path) for path in analytic_paths}
            }
        else:
            analytic_positions[kind] = {"read_error": index}
    analytic = {"observed": stamp(), "canonical": head, "registered_statement": analytic_parent,
                "current_canonical_blobs": {path: entries.get(path) for path in analytic_paths},
                "production_positions": analytic_positions,
                "scope": "Exact primary-family probes; independent live branch and claim scans are still needed before claiming a target."}
    save("five-eighths-positions.json", analytic)
    print("FIVE_EIGHTHS_BEGIN", flush=True)
    print(json.dumps(analytic, sort_keys=True), flush=True)
    print("FIVE_EIGHTHS_END", flush=True)
    req=subprocess.run(["curl","-fsSL","--max-time","40","--retry","1",
        "https://www.lefttosolve.com/api/submissions/fe43ccb89e449221d4f9f600"],capture_output=True)
    packet=json.loads(req.stdout) if req.returncode==0 else {"curl_exit":req.returncode}
    save("signed-publication.json",{"observed":stamp(),"head":head,"paths":paths,"upstream":{p:entries.get(p) for p in paths},
        "path_indices":pending,"already_signed_packet":packet})
    if packet.get("id") != "fe43ccb89e449221d4f9f600" or not isinstance(packet.get("receipts"), list):
        raise ValueError("the live signed submission could not be read")
    by_path = {row["path"]: row for row in packet["receipts"]}
    if set(by_path) != set(SIGNED) or len(packet["receipts"]) != len(SIGNED):
        raise ValueError("signed path set differs from the original six receipts")
    comparisons = {}
    for path, (seq, blob, digest) in SIGNED.items():
        row = by_path[path]
        if (row["seq"], row["gitBlob"], row["sha256"]) != (seq, blob, digest):
            raise ValueError("original signed receipt identity differs: " + path)
        current_blob = entries.get(path)
        current_digest = None
        if current_blob:
            raw = subprocess.check_output(["git", "-C", str(ROOT), "show", head + ":" + path], timeout=120)
            if hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != current_blob:
                raise ValueError("canonical source bytes do not reproduce Git blob " + path)
            current_digest = hashlib.sha256(raw).hexdigest()
        comparisons[path] = {"seq": seq, "signed_state": row["state"], "signed_sha256": digest,
                             "canonical_blob": current_blob, "canonical_sha256": current_digest,
                             "exact_on_canonical": current_blob == blob and current_digest == digest}
    save("all-six-signed-paths.json", {"observed": stamp(), "canonical": head, "paths": comparisons})
    print("SIGNED_SIX_BEGIN", flush=True)
    print(json.dumps(comparisons, sort_keys=True), flush=True)
    print("SIGNED_SIX_END", flush=True)
    delivery = fork_delivery(head, entries)
    save("w241-fork-delivery.json", delivery)
    print("W241_DELIVERY_BEGIN", flush=True)
    print(json.dumps(delivery, sort_keys=True), flush=True)
    print("W241_DELIVERY_END", flush=True)
    for name,rec in pending.items():print(name,"indexed",len(rec.get("earliest",{})),"curl",rec.get("curl_exit",0),flush=True)
    print("PUBLICATION_RESPONSES_BEGIN", flush=True)
    print(json.dumps(log_summary({"canonical":head,"upstream":{p:entries.get(p) for p in paths},
        "path_indices":pending,"signed_packet":packet}), sort_keys=True), flush=True)
    print("PUBLICATION_RESPONSES_END", flush=True)


if __name__=="__main__":
    main()
