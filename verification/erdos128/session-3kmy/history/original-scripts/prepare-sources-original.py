"""Reconstruct all archived ordinary proofs and their exact split replacements."""
from collections import defaultdict
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

orig = "5fea72e026cb2478884322aa310bc4f8d81a6fcd"
ledger = "270eabbd23888ace436a420d13f48c1b3749b476"
replay = "18232b1132aaeebaea1f95ba934a20bfc2c2288e"
assembly = "3fc00dd6f137b9b321441f6398ab1ba6149a559f"
root = "research/math-fleet/workers/"
ordinary = root + "w160/verification/ordinary-991-provenance/"
old = root + "w160/verification/ordinary-native-replay/"
geom = root + "w160/vega16/ten/geometric-991/"
repo = Path("inputs").resolve()
src = Path("source").resolve()
obj = Path("archived").resolve()
stage = Path("inputs-to-replay").resolve()
for folder in [repo, src, obj, stage]:
    folder.mkdir(exist_ok=True)

def call(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def fetch(sha):
    assert re.fullmatch("[0-9a-f]{40}", sha)
    call("git", "-C", repo, "fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none", "origin", sha)

def get(sha, source, dest):
    with dest.open("wb") as stream:
        call("git", "-C", repo, "show", sha + ":" + source, stdout=stream)

call("git", "init", "--quiet", repo)
call("git", "-C", repo, "remote", "add", "origin", "https://github.com/tharunekam/math-work.git")
known = {orig, ledger, replay, assembly}
for sha in sorted(known):
    fetch(sha)
for name in ["origins.json","modules.json","materialize.mjs","vertex-equalities.json","check-vertices.mjs"]:
    get(orig, ordinary+name, stage/name)
pins = json.loads((stage/"origins.json").read_bytes())
for sha in sorted({i["ref"] for i in pins["pins"].values()} - known):
    fetch(sha)
call("node", stage/"materialize.mjs", repo, src)
call("node", stage/"check-vertices.mjs", repo, src)
for name in ["certificate.json","assembly-inputs.json","emit-991.mjs"]:
    get(assembly, geom+name, stage/name)
call("node", stage/"emit-991.mjs", src)
get(replay, old+"bind_split.py", stage/"bind_split.py")
get(replay, old+"split-19.json.gz", stage/"split-19.json.gz")
get(ledger, root+"w9061605/verification/ten-class/artifacts.json", stage/"artifacts.json")
native = json.loads(gzip.decompress((stage/"split-19.json.gz").read_bytes()))
places = {a["id"]:a for a in json.loads((stage/"artifacts.json").read_bytes())}
groups = defaultdict(list)
for mod, row in native.items():
    groups[row["artifact"]].append(int(mod.removeprefix("Root")))
assert len(native)==19 and sum(len(r["ordered_slices"]) for r in native.values())==932
spec = importlib.util.spec_from_file_location("bound_split", stage/"bind_split.py")
bridge = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bridge)
overlay = Path("accepted-split-source")
overlay.mkdir()
archives = {}
for ident, numbers in sorted(groups.items()):
    path = stage/(str(ident)+".zip")
    with path.open("wb") as out:
        call("gh","api", f"repos/tharunekam/math-work/actions/artifacts/{ident}/zip", stdout=out)
    found = bridge.bind(path, places[ident], src, overlay, sorted(numbers))
    with ZipFile(path) as z:
        sums = {name:h for h,name in (line.split("  ",1) for line in z.read("SHA256SUMS").decode().splitlines())}
        for name, data in found.items():
            assert data == native[name], name
            for module, h in data["archived_objects"].items():
                for suffix in [".olean",".olean.private",".olean.server",".ir"]:
                    member = "objects/"+module+suffix
                    if suffix!=".olean" and member not in sums:
                        continue
                    raw = z.read(member)
                    assert digest(raw)==sums[member] and (suffix!=".olean" or digest(raw)==h)
                    output = obj/(module+suffix)
                    if output.exists():
                        assert output.read_bytes()==raw
                    else:
                        output.write_bytes(raw)
                    archives[output.name]=digest(raw)
    path.unlink()
for p in overlay.glob("*.lean"):
    os.replace(p, src/p.name)
mods = json.loads((stage/"modules.json").read_bytes())
agg = json.loads((stage/"assembly-inputs.json").read_bytes())
order = []
for m in mods["order"]:
    if m in native:
        order.extend(native[m]["ordered_slices"])
    order.append(m)
assert len(order)==len(set(order))==2137
assert digest(("\n".join(order)+"\n").encode())=="8d6c143a1ed04305ca6ed9b9fd4990326410aa00ba2d2e474cfb26e5d0467df4"
shared = list(pins["shared_sources"])
cached = {k.removesuffix(".olean") for k in archives if k.endswith(".olean")}
direct = [m for m in mods["order"] if re.fullmatch(r"Root[0-9]+",m) and
          m not in cached and mods["imports"][m]==["TenCover"]]
# Largest sources first and greedy load balancing; each declaration has exactly one owner.
shards = [[] for _ in range(12)]
sizes = [0]*len(shards)
for m in sorted(direct,key=lambda m:(-(src/(m+".lean")).stat().st_size,m)):
    shard = min(range(len(shards)),key=sizes.__getitem__)
    shards[shard].append(m)
    sizes[shard] += (src/(m+".lean")).stat().st_size
remaining = [m for m in order if m not in cached and m not in set(direct)]
assert len(remaining)+len(direct)+len(cached)==len(order)
aggregate = [m["module"] for m in agg["modules"]]
assert aggregate[-1]=="OriginalTenClass" and len(aggregate)==44
sources = {p.stem:digest(p.read_bytes()) for p in src.glob("*.lean")}
assert set(sources)==set(order)|set(shared)|set(aggregate)
(src/"plan.json").write_text(json.dumps(dict(shared=shared, shards=shards, archived=archives,
    remaining=remaining, aggregate=aggregate, sources=sources), sort_keys=True)+"\n")
for directory, archive in [(src,"ten-source.tar.gz"),(obj,"ten-archived.tar.gz")]:
    call("tar","-czf",archive,"-C", directory,".")
print("Checked",len(sources),"source modules;",len(cached),"archived Lean modules;",
      len(direct),"independent recompiles;",len(remaining),"dependent modules;",len(aggregate),"assembly modules.")
