#!/usr/bin/env python3
"""Independent ordinary-monomial review of the complete oriented D2 packet.

This new full-packet profile is separate from the conditional adaptive verifier.
It retains the original cab699 verify_rlt.py graph, capacity-dual and ordered-edge
energy routines and independently checks 105 ordinary monomial coefficients.
It never imports a numerical solver, rewrites the packet, adds seed premises, or
claims a Lean theorem. Session sess-20261214-0605-46fb.
"""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256, sha1
from datetime import datetime, timezone
import argparse, io, json, re, runpy, sys, tarfile, time

PACKET_SHA = "ca9e3d85f17b712eb56b81abf87957a4c91475f86789dcc8daba40faa1f3826b"
SNAPSHOT_SHA = "d685d8a96360dac392fd60de9891abe1acaff5a40c24c18ae833e8bee073ee3c"
BINDING = "6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"
ORIGINAL_PINS = {
 "verify_rlt.py": "e3d42151539e638de3d6ddcea6cece0910b5d2653defd96c466d82d9e4b92cc8",
 "verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
 "manifest.json": "ee129482cbd617c800a1be0b218c64dee51275e28d44d54e3ece442801eac028"}
SOURCE_PINS = {
 "recursive_complete.py": "54db52632c46cde49c7cc4cd5e729f005141def4f8e9fa8ec4dd9228dcfccd30",
 "recursive_sos.py": "795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
 "complete_candidates.py": "c6f49ee0a0f6f31ecacd137bc56384a8d1e5f1e03a157d5febb0a8fb38862189",
 "rlt_search.py": "a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
 "verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667"}
MAXIMAL = [1038,1052,1336,2360,2416,2528,4544,4615,4739,4801,5127,5376,8206,8220,8711,8835,8897,10296,10352,10464,10944]
EXPECTED_EDGES = [[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[7,10],[8,9],[8,14],[9,10],[10,11],[10,14],[11,12],[12,14]]
NODE_NAME = re.compile(r"(node|leaf)-([0-9]{5})[.]json")
SESSION = "sess-20261214-0605-46fb"

def require(ok, message):
    if not ok: raise ValueError(message)

def digest(raw): return sha256(raw).hexdigest()
def canonical(j): return json.dumps(j, sort_keys=True, separators=(",", ":"))
def no_duplicate(pairs):
    d = {}
    for k,v in pairs:
        require(k not in d, "duplicate JSON key")
        d[k] = v
    return d
def reject_constant(value): raise ValueError("nonfinite JSON number: " + value)
def decode(raw): return json.loads(raw, object_pairs_hook=no_duplicate, parse_constant=reject_constant)
def rational(s):
    require(type(s) is str and len(s) <= 2000, "exact rational must be a bounded string")
    return F(s)
def row(value):
    require(type(value) is list and len(value) == 2, "row arity")
    a,b = value
    require(type(a) is list and len(a) == 14 and all(type(x) is int for x in a) and any(a), "integer split normal")
    return tuple(a), rational(b)
def path_value(path):
    require(type(path) is list, "signed path list")
    return tuple(row(x) for x in path)
def encoded(path): return [[list(a), str(b)] for a,b in path]
def negative(r): return tuple(-x for x in r[0]), -r[1]
def write_new(path, value):
    require(not path.exists(), "refusing to overwrite report")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2)+"\n")

def original(source_root, packet_path):
    for name,pin in ORIGINAL_PINS.items():
        require(digest((source_root/"inputs"/name).read_bytes()) == pin, "original source hash: " + name)
    for name,pin in SOURCE_PINS.items():
        p = source_root/("inputs" if name in ("verify.py","rlt_search.py") else "search/sos")/name
        require(digest(p.read_bytes()) == pin, "search source hash: "+name)
    manifest = decode((source_root/"inputs/manifest.json").read_bytes())
    require(next(x["sha256"] for x in manifest["files"] if x["local_name"] == "verify_rlt.py") == ORIGINAL_PINS["verify_rlt.py"],
            "original verifier manifest pin")
    p = (source_root/"inputs/verify_rlt.py").resolve()
    old = sys.argv
    sys.argv = [str(p), "--certificate", str(packet_path.resolve()), "--mask", "24575",
                "--heavy", "0,1,2,3,4,5,6,7", "--alpha", "2/5", "--order", "0,5"]
    sys.path.insert(0, str(p.parent))
    try: v = runpy.run_path(str(p), run_name="immutable_original_verifier")
    finally: sys.argv = old
    require(v["N"] == 14 and list(v["LABELS"]) == list(range(13))+[14], "exact D2 labels")
    require(sorted(map(list,v["EDGES"])) == EXPECTED_EDGES, "exact 33 undirected D2 edges")
    require(len(v["PAIRS"]) == 105, "ordinary monomial dimension")
    return v

def expected_domain(v):
    return {"vertices":list(v["LABELS"]),"edges":EXPECTED_EDGES,
            "heavy":list(range(8)),"alpha":"2/5","orientation":[[0,5]]}

def header(packet, domain):
    require(type(packet) is dict and set(packet) in
        ({"alpha","orientation","tree","domain","binding"},
         {"alpha","orientation","tree","domain","binding","sources"}), "full packet fields; no extra premises")
    require(packet["alpha"] == "2/5" and packet["orientation"] == [[0,5]], "full packet alpha/order")
    require(packet["domain"] == domain and packet["binding"] == BINDING, "full packet domain/binding")
    if "sources" in packet: require(packet["sources"] == SOURCE_PINS, "packet source pins")
    require(digest(canonical({"domain":domain,"sources":SOURCE_PINS}).encode()) == BINDING, "binding recomputation")

def base_rows(v):
    masks = []
    for mask in range(1 << 14):
        a = v["mask_row"](mask)
        if v["ind"](a) and all(a[i] or not v["ind"](v["add"](a,v["IDENTITY"][i])) for i in range(14)):
            masks.append(mask)
    require(masks == MAXIMAL, "independent graph enumeration of all 21 maximal sets")
    rows = [(tuple(-x for x in v["mask_row"](m)), -F(2,5)) for m in masks]
    rows += [(tuple(int(x in range(8)) for x in v["LABELS"]), F(1,2)),
             (tuple(int(x == 0)-int(x == 5) for x in v["LABELS"]), F(0))]
    require(len(rows) == 23, "exactly 23 base rows")
    return rows

def check_leaf(v, node, rows, path):
    require(type(node) is list and len(node) == 2 and node[0] == "q", "q leaf shape")
    proof = node[1]
    require(type(proof) is list and len(proof) == 3 and all(type(x) is list for x in proof), "q payload")
    products, halves, squares = proof
    normals = list(v["IDENTITY"])+[tuple(F(x)-b for x in a) for a,b in rows]
    remain = [F(x,25) for x in v["product"](v["ONES"],v["ONES"])]
    for term in products:
        require(type(term) is list and len(term) == 3, "product term")
        i,j,text = term; q = rational(text)
        require(type(i) is int and type(j) is int and 0 <= i <= j < len(normals) and q >= 0, "product multiplier")
        remain = [x-q*y for x,y in zip(remain,v["product"](normals[i],normals[j]))]
    for term in squares:
        require(type(term) is list and len(term) == 2, "square term")
        a,text = term; q = rational(text)
        require(type(a) is list and len(a) == 14 and all(type(x) is int for x in a) and q >= 0, "square multiplier")
        remain = [x-q*y for x,y in zip(remain,v["product"](a,a))]
    total = F(0)
    for term in halves:
        require(type(term) is list and len(term) == 5, "half shape")
        mask,p,text,lower,upper = term; q = rational(text)
        require(type(mask) is int and type(p) is int and 0 <= mask < (1 << 14) and 0 <= p < 14 and not(mask >> p & 1) and q > 0, "half weights/mask/pivot")
        a = v["mask_row"](mask)
        for dual in (lower,upper):
            require(type(dual) is list and all(type(t) is list and len(t) == 2 and type(t[0]) is int for t in dual), "dual shape")
            for _,s in dual: rational(s)
        require(v["derive"](rows,tuple(-x for x in a),lower) >= -F(1,2), "lower half capacity")
        require(v["derive"](rows,v["add"](a,v["IDENTITY"][p]),upper) >= F(1,2), "upper half capacity")
        forms = [v["IDENTITY"][i] if a[i] else v["ZERO"] for i in range(14)]
        forms[p] = tuple(F(1,2)-x for x in a)
        require(all(sum(form[i] for form in forms) == F(1,2) for i in range(14)), "exact half mass")
        remain = [x-q*y for x,y in zip(remain,v["witness_energy"](mask,p))]
        total += q
    require(total == 1, "mixture total one")
    require(len(remain) == 105 and all(x >= 0 for x in remain), "nonnegative 105-coefficient residual")
    return {"path_sha256":digest(canonical(encoded(path)).encode()),"depth":len(path),
            "products":len(products),"halves":len(halves),"squares":len(squares),
            "positive_residuals":sum(x>0 for x in remain),"minimum_residual":str(min(remain))}

def vector_review(v, packet):
    rows = base_rows(v); stats = []; splits = 0
    def visit(node,path):
        nonlocal splits
        require(type(node) is list and node, "tree node shape")
        if node[0] == "q": stats.append(check_leaf(v,node,rows,path)); return
        require(node[0] == "b" and len(node) == 5, "complete binary branch shape")
        positive = row([node[1],node[2]]); splits += 1
        rows.append(positive); visit(node[3],path+(positive,))
        rows[-1] = negative(positive); visit(node[4],path+(negative(positive),)); rows.pop()
    visit(packet["tree"],())
    require(len(rows) == 23 and splits+1 == len(stats), "full empty-root binary coverage")
    return {"leaves":len(stats),"branches":splits,"products":sum(s["products"] for s in stats),
            "halves":sum(s["halves"] for s in stats),"capacity_duals":2*sum(s["halves"] for s in stats),
            "squares":sum(s["squares"] for s in stats),"monomial_entries_checked":105*len(stats),
            "maximum_depth":max(s["depth"] for s in stats),"leaf_details":stats}

def authenticate_archive(archive_path, packet, domain):
    raw = archive_path.read_bytes(); entries = {}; expanded = 0
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as tf:
        for m in tf.getmembers():
            require(m.isfile() and not m.issym() and not m.islnk(), "regular archive members only")
            parts = m.name.split("/")
            require(len(parts) == 2 and parts[0] == "block-8-snapshot" and
                    (parts[1] == "snapshot.json" or NODE_NAME.fullmatch(parts[1])), "canonical archive name")
            name = parts[1]
            require(name not in entries and 0 < m.size <= 4_000_000 and len(entries) < 3000, "archive size/count/duplicate")
            expanded += m.size; require(expanded < 80_000_000, "archive expanded bound")
            b = tf.extractfile(m).read(); require(len(b) == m.size, "archive length")
            entries[name] = b
    require("snapshot.json" in entries and digest(entries["snapshot.json"]) == SNAPSHOT_SHA, "immutable snapshot hash")
    manifest = decode(entries.pop("snapshot.json"))
    require(manifest["schema"] == "D2_IMMUTABLE_CACHE_SNAPSHOT_V1" and manifest["skipped"] == [] and
            manifest["maximum_node_filter"] is None, "unfiltered complete snapshot")
    require(manifest["domain"] == domain and manifest["binding"] == BINDING and
            manifest["sources"] == SOURCE_PINS and manifest["alpha"] == "2/5", "manifest exact binding")
    names = set(); records = {}; ids = set()
    for item in manifest["files"]:
        name = item["name"]; require(name not in names and name in entries, "snapshot inventory name")
        names.add(name); b = entries[name]
        require(type(item["bytes"]) is int and len(b) == item["bytes"] and digest(b) == item["sha256"], "record hash/size")
        record = decode(b); match = NODE_NAME.fullmatch(name)
        require(record["domain"] == domain and record["binding"] == BINDING and
                record["sources"] == SOURCE_PINS and record["alpha"] == "2/5", "raw record binding")
        path = path_value(record["path"]); nid = record["node"]
        require(type(nid) is int and nid > 0 and int(match[2]) == nid and nid not in ids, "unique filename/node")
        require(type(record["depth"]) is int and record["depth"] == len(path) and path not in records, "raw signed path")
        require(("tree" in record) != ("split" in record) and (match[1] == "leaf") == ("tree" in record), "raw node constructor")
        ids.add(nid); records[path] = (name, record)
    require(names == set(entries) and ids == set(range(1,2544)) and len(records) == 2543, "complete exact archive inventory")
    require(() in records and records[()][0] == "node-00001.json", "raw empty root")
    used = set(); branches = 0; leaves = 0
    def tree(path):
        nonlocal branches, leaves
        require(path in records and path not in used, "missing/duplicate signed child")
        used.add(path); name,record = records[path]
        if "tree" in record:
            require(type(record["tree"]) is list and len(record["tree"]) == 2 and record["tree"][0] == "q", "raw q closure")
            leaves += 1; return record["tree"]
        positive = row(record["split"]); branches += 1
        return ["b",list(positive[0]),str(positive[1]),tree(path+(positive,)),tree(path+(negative(positive),))]
    assembled = tree(())
    require(used == set(records) and branches == 1271 and leaves == 1272, "full ancestry, no orphan or frontier")
    require(assembled == packet["tree"], "packet tree differs from authenticated raw records")
    return {"archive_path":str(archive_path.resolve()),"archive_sha256":digest(raw),"archive_bytes":len(raw),
            "archive_git_blob_sha":sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "snapshot_sha256":SNAPSHOT_SHA,"raw_records":len(records),"branches":branches,"q_leaves":leaves,
            "open_frontier":0,"root_record":"node-00001.json","root_path":[],
            "all_raw_hashes_checked":True,"all_signed_ancestry_checked":True,
            "full_packet_tree_equals_raw_reconstruction":True}

def self_tests(v,packet,domain):
    import copy
    results = []
    def rejects(name, fn):
        try: fn()
        except (ValueError,TypeError,KeyError): results.append(name); return
        raise AssertionError("negative test accepted: "+name)
    bad = copy.deepcopy(packet); bad["seed_path"] = []
    rejects("reject extra seed premise", lambda:header(bad,domain))
    bad = dict(packet); bad["orientation"] = [[0,5],[1,6]]
    rejects("reject extra orientation", lambda:header(bad,domain))
    node = packet["tree"]; path = ()
    while node[0] == "b":
        a = row([node[1],node[2]]); path += (a,); node=node[3]
    rows = base_rows(v)+list(path)
    good = check_leaf(v,node,rows,path)
    require(good["products"] > 0, "first real leaf test fixture")
    bad = copy.deepcopy(node); bad[1][0][0][2] = "-1"
    rejects("reject negative product weight",lambda:check_leaf(v,bad,rows,path))
    bad = copy.deepcopy(node); bad[1][2].append([[1]+[0]*13,"-1"])
    rejects("reject negative square weight",lambda:check_leaf(v,bad,rows,path))
    bad = copy.deepcopy(node); bad[1][1][0][2] = "0"
    rejects("reject nonpositive half weight",lambda:check_leaf(v,bad,rows,path))
    rejects("reject missing ancestor facets",lambda:check_leaf(v,node,base_rows(v),()))
    rejects("reject duplicate JSON keys",lambda:decode(b'{"a":1,"a":2}'))
    rejects("reject nonfinite JSON number",lambda:decode(b'{"a":NaN}'))
    return {"passed":len(results)+1,"valid_real_q_leaf_replayed":True,"negative_tests":results}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-root",type=Path,required=True)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args(); start=time.perf_counter()
    raw=args.packet.read_bytes();require(digest(raw)==PACKET_SHA,"pinned complete packet SHA256")
    packet=decode(raw);v=original(args.source_root,args.packet);domain=expected_domain(v);header(packet,domain)
    auth=authenticate_archive(args.archive,packet,domain)
    tests=self_tests(v,packet,domain)
    result=vector_review(v,packet)
    require(result["leaves"]==1272 and result["branches"]==1271,"all complete packet leaves/branches")
    report={"session_id":SESSION,"kind":"D2_FULL_ORIENTED_INDEPENDENT_ORDINARY_MONOMIAL_REPLAY",
            "status":"complete_oriented_domain_exact_pass","packet_path":str(args.packet.resolve()),
            "packet_sha256":PACKET_SHA,"reviewer_sha256":digest(Path(__file__).read_bytes()),
            "original_sources":ORIGINAL_PINS,"search_sources":SOURCE_PINS,
            "binding":BINDING,"domain":domain,"base_rows":23,"root_signed_path":[],
            "archive_authentication":auth,"self_tests":tests,"totals":result,
            "numeric_solver_acceptance_used":False,"oriented_domain_covered":True,
            "orientation_discharge_required":True,"unoriented_D2_donor_proved":False,
            "registered_root_proved":False,"lean_kernel_verdict":False,
            "python_version":sys.version,"command":sys.argv,"elapsed_seconds":time.perf_counter()-start,
            "checked_at_utc":datetime.now(timezone.utc).isoformat()}
    write_new(args.output,report)
    print(json.dumps({"status":report["status"],"totals":{k:v for k,v in result.items() if k!="leaf_details"},
                      "archive_authentication":auth,"tests":tests,"report_sha256":digest(args.output.read_bytes()),
                      "elapsed_seconds":report["elapsed_seconds"]},sort_keys=True),flush=True)

if __name__=="__main__": main()

