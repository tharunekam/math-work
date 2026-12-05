"""Extract the exact F10 closed-endpoint jet and chart consequences."""
import collections, gzip, hashlib, json, re, subprocess, sys
from pathlib import Path
p=Path(__file__).resolve().parent
work=p.parent
sys.path.insert(0,str(work/"packaging"))
from source_graph import command_nodes
before=p/"F7.lean"
after=p/"JointF10.lean"
src=after.read_bytes()
assert hashlib.sha256(src).hexdigest()=="7bbd09343fc7fb6f4d70a9b2549b7024c7271bff10a2ed48829f63934b2f3fa9"
lines=src.decode().splitlines(keepends=True)
base=json.loads((work/"abstract-trajectory-graph/source-locations.json").read_text())["modules"]
with gzip.open(work/"native-graph/native-exact-reachable.jsonl.gz","rt") as f:
    rows={r["name"]:r for r in map(json.loads,f)}
diff=subprocess.run(["git","diff","--no-index","--unified=0",str(before),str(after)],text=True,stdout=subprocess.PIPE)
assert diff.returncode==1
hunks=[(int(a),int(b or 1),int(e or 1)) for a,b,_,e in re.findall(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@",diff.stdout,re.M)]
assert len(hunks)==8
def shift(line):
    return line+sum(e-b for a,b,e in hunks if (b and a+b-1<line) or (not b and a<line))
roots=["MidpointCatalogBridge."+i for i in ("canonical_of_registered","smooth_lift","symmetric_tensor")]
roots+=["EuclideanMidpointRigidity."+i for i in ("MidpointJetEquations.of_midpoint","oriented_endpoint_chart")]
seen=set();pending=roots.copy()
while pending:
    n=pending.pop()
    if n in seen or n not in rows:continue
    seen.add(n);pending.extend(rows[n]["dependencies"])
assert set(roots)<=seen
known=collections.defaultdict(set);kept=collections.defaultdict(set)
for n,r in rows.items():
    name=re.sub(r"^_private\..*?\.\d+\.","",n);unit=r["module"]
    known[unit].add(name)
    if n in seen:kept[unit].add(name)
parts=lines[:base[0]["start"]-1]
for r in base:
    u=r["module"]
    if u not in kept:continue
    text="".join(lines[shift(r["start"])-1:shift(r["end"])])
    ls,ns=command_nodes(u,text);omit=set()
    for n in ns:
        if n.name in known[u] and n.name not in kept[u] and not any(v.startswith(n.name+".") for v in kept[u]):
            omit.update(range(n.start,n.end))
    parts.extend(["".join(l for i,l in enumerate(ls) if i not in omit),"\n"])
parts.append("""
noncomputable section
open Set
open scoped ContDiff
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic MidpointJetEquations OrientedEndpointChart)
namespace MidpointCatalogBridge

/-- The catalog's complementary midpoint condition gives both local jet identities
and the smooth oriented endpoint charts. -/
theorem registered_midpoint_has_jets_and_charts {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ ∞ B Ω)
    (symmetric : ∀ x ∈ Ω, CubicSymmetric (B x)) (midpoint : MidpointInvariant Ω B) :
    ∃ C : Space d → Cubic d, ContDiffOn ℝ ∞ C Ω ∧
      (∀ x ∈ Ω, (C x : ConnectionTensor d) = B x) ∧ MidpointJetEquations Ω C ∧
      ∀ x ∈ Ω, Nonempty (OrientedEndpointChart C x) := by
  obtain ⟨C, hC, agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    hB (fun q hq ↦ symmetric_tensor (symmetric q hq))
  have hm := canonical_of_registered hΩ hB.continuousOn hC agree midpoint
  exact ⟨C, hC, agree, MidpointJetEquations.of_midpoint hΩ hC hm,
    fun _ hx ↦ EuclideanMidpointRigidity.oriented_endpoint_chart hΩ hC hm hx⟩

#print axioms registered_midpoint_has_jets_and_charts
end MidpointCatalogBridge
end
""")
out="".join(parts).encode()
(p/"RegisteredEndpointJets.lean").write_bytes(out)
print(json.dumps({"nodes":len(seen),"modules":len(kept),"sha256":hashlib.sha256(out).hexdigest(),"bytes":len(out)}))
