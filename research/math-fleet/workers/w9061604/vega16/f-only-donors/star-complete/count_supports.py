"""Count affected original supports by reconstructing the full F-only census."""
import importlib.util
import json
from pathlib import Path

base = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("donor_finite_verifier",base/"verify.py")
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)
graph = support.vega_edges()
has_f = support.upward_closure(support.embedding_images(support.F,graph))
has_g = support.upward_closure(support.embedding_images(support.grotzsch_edges(),graph))
family = {m for m in range(1<<16) if has_f[m] and not has_g[m]}
coarse = {m for m in family if m&255 and all(m&(1<<x|1<<y) for x,y in support.CROWN_PAIRS)}
rows = json.loads((base/"maps.json").read_bytes())["maps"]
for row in rows:
    support.check_map(row,graph)
star = [r["source"] for r in rows if r["target"]==16383 and r["core_image"]==[4,9,12]]
others = [r["source"] for r in rows if r["source"] not in star]
solved = {m for m in family if any(m&s==m for s in star)}
remaining = {m for m in family if any(m&s==m for s in others)}
assert solved <= coarse and not solved & remaining and solved|remaining == family
assert len(solved)==76 and len(coarse-solved)==478
print(json.dumps({"source_masks":star,"distinct_coarse_supports":len(solved),
                  "coarse_F_only_total":len(coarse),"coarse_F_only_remaining":len(coarse-solved),
                  "by_support_size":{k:sum(m.bit_count()==k for m in solved) for k in range(11,15)}},indent=2))
