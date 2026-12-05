"""Extract the exact fourth-derivative equation for multiplication by any common fixed direction."""
from collections import defaultdict
from pathlib import Path
import gzip
import hashlib
import json
import re
import sys

p = Path(__file__).resolve().parent
work = p.parent
sys.path.insert(0, str(work / "packaging"))
from source_graph import command_nodes

prefix = "EuclideanMidpointRigidity."
roots = [prefix+n for n in ("QuarticOn.of_midpoint", "weighted_killing_order",
          "FixedAxis.weighted_killing", "fixed_slice_constant", "K_neg_coeff", "K_sub_coeff",
          "directions.linear_map", "directions.congr_germ")]
roots += ["MidpointCatalogBridge."+n for n in ("canonical_of_registered", "smooth_lift", "symmetric_tensor")]
source = (p/"F7.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8"
lines = source.decode().splitlines(keepends=True)
with gzip.open(work/"native-graph/native-exact-reachable.jsonl.gz", "rt") as f:
    records = {r["name"]:r for r in map(json.loads,f)}
ranges = json.loads((work/"abstract-trajectory-graph/source-locations.json").read_bytes())["modules"]
seen, pending = set(), roots.copy()
while pending:
    name = pending.pop()
    if name not in records or name in seen:
        continue
    seen.add(name)
    pending.extend(records[name]["dependencies"])
assert set(roots) <= seen, set(roots)-seen
known, kept = defaultdict(set), defaultdict(set)
for name, row in records.items():
    short = re.sub(r"^_private\..*?\.\d+\.","",name)
    unit = row["module"]
    known[unit].add(short)
    if name in seen:
        kept[unit].add(short)
chunks = lines[:ranges[0]["start"]-1]
for span in ranges:
    unit = span["module"]
    if unit not in kept:
        continue
    body, nodes = command_nodes(unit,"".join(lines[span["start"]-1:span["end"]]))
    omit = set()
    for node in nodes:
        if node.name in known[unit] and node.name not in kept[unit] and not any(n.startswith(node.name+".") for n in kept[unit]):
            omit.update(range(node.start,node.end))
    chunks += ["".join(l for i,l in enumerate(body) if i not in omit), "\n"]
proof = "".join(chunks).replace("import OMAStatements.S_arxiv_2609_07551",
    "import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1",1)
raw = (p/"raw_scalar_jet_transfer.lean.inc").read_text()
readout = raw[raw.index("private def boundedReadout"):raw.index("private theorem native_scalar_law_of_readout")]
wrapper = (p/"registered_fourth_range.lean.inc").read_text()
mark = "namespace MidpointCatalogBridge.PolynomialRange\n"
wrapper = wrapper.replace(mark,mark+"open EuclideanMidpointRigidity (cubicNormedAddCommGroup cubicNormedSpace)\n"+readout+"\n",1)
proof += wrapper
destination = p/"child-stage/proofs/arxiv-2609.07551.R1.H2.R1.H2.R1.H1.R1.H1.lean"
destination.write_text(proof)
print(json.dumps(dict(bytes=len(proof.encode()),nodes=len(seen),modules=len(kept),sha256=hashlib.sha256(proof.encode()).hexdigest())))
