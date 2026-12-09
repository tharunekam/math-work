"""Write all numeric rank-six routing and active rank-seven transition proofs."""
from argparse import ArgumentParser
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import tempfile

parser = ArgumentParser(description=__doc__)
parser.add_argument("generator", type=Path)
parser.add_argument("data", type=Path)
parser.add_argument("stage", type=Path)
args = parser.parse_args()
spec = spec_from_file_location("indexed", args.generator)
indexed = module_from_spec(spec)
spec.loader.exec_module(indexed)
out = args.stage
out.mkdir(exist_ok=True, parents=True)
route = json.loads((args.data / "filter-six.json").read_bytes())
step = json.loads((args.data / "rank-7.json").read_bytes())
assert [p for p, _ in step["parents"]] == route["active"]
assert len(route["full"]) == len(route["routing"]) == 4823
assert len(route["active"]) == 352 and len(step["models"]) == 9563
assert sum(len(e) for _, e in step["parents"]) == 24071
chunk, block = 8, 4
def rename(s):
    return s.replace("E19IndexedRank", "E19SurvivorRank")
with tempfile.TemporaryDirectory() as t:
    generated = Path(t)
    meta = indexed.generate(generated, 7, step, chunk, block)
    for name in meta["modules"]:
        (out / (rename(name)+".lean")).write_text(rename((generated / (name+".lean")).read_text()))
modules = [rename(m) for m in meta["modules"]]
audits = {rename(k): rename(v) for k, v in meta["audits"].items()}
fullmods, owners = indexed.bank(out, 6, route["full"], chunk, block)
modules += fullmods
addresses = indexed.codebook(route["active"])
pages = []
def region(lo, hi):
    return f"route{lo}to{hi}"
def term(lo, hi, cutoff, leaf, page):
    return indexed.expression(lo,hi,leaf,lambda l,r: "(routeBranch "+l+" "+r+")",cutoff,page)

for lo, hi in indexed.segments(0,len(route["full"]),chunk):
    name = "E19SurvivorRouteSixPage" + str(lo)
    th = region(lo, hi)
    lines = ["open E19SurvivorRouter"]
    for i in range(lo, hi):
        p, chosen = route["full"][i], route["routing"][i]
        rows = indexed.natlist(p)
        if "active" in chosen:
            assert route["active"][chosen["active"]] == p
            proof = f"keepLeaf {rows} E19SurvivorRank6.bank {addresses[tuple(p)]} (by decide +kernel)"
        else:
            proof = f"cutLeaf {rows} E19SurvivorRank6.bank {chosen['colors']} {chosen['code']} (by decide +kernel)"
        lines += [f"private theorem item{i} : Routed (.leaf {rows}) E19SurvivorRank6.bank :=", "  "+proof]
    lines += [f"theorem {th} : Routed E19IndexedRank6.bank{lo}to{hi} E19SurvivorRank6.bank :=",
              "  " + term(lo,hi,0,lambda i:"item"+str(i),None), "#print axioms "+th]
    indexed.write(out,name,[owners[lo],"E19SurvivorRank6Bank","E19SurvivorRouter"],"E19SurvivorRouteSix",lines)
    modules.append(name); pages.append(name); audits[name]="E19SurvivorRouteSix."+th
name="E19SurvivorRouteSix"
indexed.write(out,name,[fullmods[-1],*pages],name,["open E19SurvivorRouter",
    "theorem routed : Routed E19IndexedRank6.bank E19SurvivorRank6.bank :=",
    "  "+term(0,len(route["full"]),chunk,None,region),"#print axioms routed"])
modules.append(name);audits[name]=name+".routed"
name="E19PrunedSixToSeven"
indexed.write(out,name,["E19SurvivorRouteSix","E19SurvivorRank7Transition"],name,[
    "open E19SurvivorRouter E19CensusInduction E19Unordered",
    "theorem covers_or_cut {m : Nat} {old : List Nat}",
    "    (represented : ∃ p ∈ E19IndexedRank6.bank.rows, Equivalent 12 old p)",
    "    (legal : Legal (m :: old)) (distinct : old.Nodup) :",
    "    CutWitness old E19IndexedRank6.bank ∨",
    "      ∃ q ∈ E19SurvivorRank7.bank.rows, Equivalent 12 (m :: old) q :=",
    "  applyLayer E19SurvivorRouteSix.routed E19SurvivorRank7.transition represented legal distinct",
    "#print axioms covers_or_cut"])
modules.append(name);audits[name]=name+".covers_or_cut"
(out/"indexed-rank-7.json").write_text(json.dumps({
    "parents":len(step["parents"]), "models":len(step["models"]),
    "edges":sum(len(e) for _, e in step["parents"]),"modules":modules,"audits":audits
},indent=2)+"\n")
print(f"{len(modules)} modules, {len(audits)} declaration audits",flush=True)

active_modules = [m for m in modules if m.startswith("E19SurvivorRank6Bank")]
route_modules = fullmods + active_modules + pages + ["E19SurvivorRouteSix"]
step_modules = [m for m in modules if m not in set(route_modules)]
for label, selected in [("routes",route_modules),("transition",step_modules)]:
    (out/(label+"-plan.json")).write_text(json.dumps({
        "parents":len(step["parents"]), "models":len(step["models"]),
        "edges":sum(len(es) for _,es in step["parents"]), "modules":selected,
        "audits":{m:audits[m] for m in selected if m in audits}
    },indent=2)+"\n")
