"""Join independently verified older fleet paths to two immutable public PR inventories."""
from pathlib import Path
import argparse
import collections
import hashlib
import json
import lzma
import re


def required_parent(path):
    kind, stem = path.split("/", 1)
    stem = stem.removesuffix(".lean").removesuffix(".disproof")
    if kind == "reductions":
        stem = re.sub(r"\.R[0-9]+$", "", stem)
    matched = re.fullmatch(r"(.+\.R[0-9]+)\.H[0-9]+", stem)
    return "reductions/" + matched.group(1) + ".lean" if matched else None


def join(scoped, archive, out):
    definitions = json.loads(scoped.read_bytes())
    sources = {r["path"]: r for r in definitions["inputs"]}
    destinations = set(sources)
    parents = set()
    for row in sources.values():
        derived = required_parent(row["path"])
        recorded = row["prerequisites"]
        indexed_parents = [p for p in recorded if p.startswith(("proofs/", "reductions/"))]
        if indexed_parents and derived not in indexed_parents:
            raise ValueError(("different prerequisite", row["path"], derived, indexed_parents))
        parents.update(indexed_parents)
        if derived:
            parents.add(derived)
    all_paths = destinations | parents
    records = {}
    snapshots = []
    for name, sha, size, count in [
        ("actual-paths.json.xz", "b40a36cc11c9f45efed5d185251247233f390ede146ca18751598db5877c0fd5", 2356192,5983),
        ("supplemental-paths.json.xz", "f41bf87d4ac560d164a9f7fe5423866f1c118c66db0a095bcc4577ddaaef7fd0",793448,1681)]:
        raw = (archive/name).read_bytes()
        assert len(raw)==size and hashlib.sha256(raw).hexdigest()==sha
        index = json.loads(lzma.decompress(raw))
        assert index["schema"]==1
        heads = index["heads"]
        assert sum(q[0]!="main" for q in heads)==count
        local = 0
        for path, blob, pat in index["paths"]:
            if path not in all_paths:
                continue
            mask = int(index["patterns"][pat],16)
            while mask:
                bit = mask & -mask
                pr,head,*rest = heads[bit.bit_length()-1]
                mask ^= bit
                if pr=="main":
                    continue
                number = str(pr).split("@", 1)[0]
                if not number.isdecimal():
                    raise ValueError(("invalid PR label",pr))
                key = (int(number),head,path,blob)
                records.setdefault(key,set()).add(name)
                local +=1
        snapshots.append({"name":name,"sha256":sha,"bytes":size,"immutable_pr_heads":count,
                          "archived_path_blob_pairs":len(index["paths"]),"matched_memberships":local})
    rows=[]
    for (pr,head,path,blob),names in sorted(records.items()):
        expected=sources.get(path,{}).get("expected",[])
        rows.append({"pr":pr,"head":head,"path":path,"blob":blob,
                     "byte_match":blob in expected if expected else None,
                     "role":"destination" if path in destinations else "prerequisite",
                     "indices":sorted(names)})
    summary={"archive_ref":definitions["archive_ref"],"destinations":len(destinations),
             "sources_with_content_hashes":sum(bool(s["expected"]) for s in sources.values()),
             "total_distinct_queried_paths":len(all_paths),"snapshots":snapshots,
             "matching_pr_revision_path_blobs":len(rows),
             "unique_matching_prs":len({v["pr"] for v in rows}),
             "distinct_destination_overlap":len({v["path"] for v in rows if v["role"]=="destination"}),
             "distinct_exact_source_overlap":len({v["path"] for v in rows if v["byte_match"]}),
             "input_sha256":hashlib.sha256(scoped.read_bytes()).hexdigest()}
    out.mkdir(exist_ok=True,parents=True)
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    (out/"matches.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")
    print(json.dumps(summary,sort_keys=True),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("scope",type=Path);p.add_argument("archive",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();join(a.scope,a.archive,a.out)
