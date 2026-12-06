"""Replace repeated subtrees in a verified aligned export by audited residue transports."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
def load_leaf_exporter():
    path = HERE.parents[1] / "exact61/export_lean.py"
    spec = importlib.util.spec_from_file_location("weighted_leaves", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def phase_id(fixed):
    return ",".join(f"{p}.{r}" for p,r in fixed)


def move_back(sign, shift):
    if sign == -1:
        if shift < 0:
            raise ValueError("negative reflection does not meet the positive interval")
        return f"(fun n => {shift} - n)", f"(fun p r => {shift} + p - r)"
    if sign != 1:
        raise ValueError("invalid affine sign")
    if shift < 0:
        return f"(fun n => n - {-shift})", f"(fun _p r => r + {-shift})"
    return f"(fun n => n + {shift})", f"(fun p r => r + p - {shift} % p)"


def main():
    baseline, target, out, audit_path = (Path(arg).resolve() for arg in sys.argv[1:])
    compact = target / "compact"
    plan = json.loads((target / "alignment.json").read_bytes())
    shared = json.loads((compact / "sharing.json").read_bytes())
    manifest = json.loads((compact / "aligned-manifest.json").read_bytes())
    cutoff, width = plan["cutoff"], plan["length"]
    if (shared["cutoff"], shared["length"], shared["roots"]) != (cutoff, width, plan["representatives"]):
        raise ValueError("shared input identities differ")
    witness = json.loads((target / f"witness{cutoff}.json").read_bytes())
    core = load_leaf_exporter()
    core.NAMESPACE, core.LENGTH, core.PRIMES = f"Fleet687.Exact{cutoff}", width, tuple(witness["primes"])
    out.mkdir(parents=True)
    base_modules = (baseline / "modules.txt").read_text().splitlines()
    fixed_modules = [m for m in base_modules if not m.startswith(f"Leaves{cutoff}_") and m != f"Cases{cutoff}"]
    for module in fixed_modules:
        shutil.copyfile(baseline / (module + ".lean"), out / (module + ".lean"))

    def root_phase(label):
        return [(2,0),(3,int(label[0])),(5,int(label[1]))]

    nodes = {}
    def collect(tree, fixed):
        id = phase_id(fixed)
        if id in nodes:
            raise ValueError("duplicate original phase")
        children = []
        if "prime" in tree:
            p = tree["prime"]
            if len(tree["children"]) != p:
                raise ValueError("incomplete original split")
            children = [collect(child, fixed+[(p,r)]) for r,child in enumerate(tree["children"])]
        nodes[id] = fixed, tree, children
        return id

    roots = []
    for entry in manifest["representatives"]:
        label = entry["label"]
        raw = (compact / "profiles" / (label + ".json")).read_bytes()
        if len(raw) != entry["bytes"] or sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("source profile changed")
        row = json.loads(raw)
        fixed = root_phase(label)
        if row["profile"] != [r for _,r in fixed]:
            raise ValueError("source profile has different classes")
        roots.append(collect(row["tree"], fixed))

    links = {e["target"]:e for e in shared["links"]}
    if len(links) != len(shared["links"]):
        raise ValueError("duplicate target in shared graph")
    leaves, joins, transfers = [], [], []
    finished, active, used_links = set(), set(), set()
    def emit(id):
        if id in finished:
            return
        if id in active:
            raise ValueError("cyclic theorem dependence")
        active.add(id)
        fixed, node, children = nodes[id]
        if id in links:
            link = links[id]
            previous = link["source"]
            emit(previous)
            origin = nodes[previous][0]
            proof = "transport_" + core.name(fixed)
            move, back = move_back(link["sign"], link["shift"])
            transfers.append((proof,
                f"theorem {proof} : Fleet687.Weighted.TransportOK spec "
                f"{core.literal(reversed(origin))} {core.literal(reversed(fixed))}\n"
                f"    {move} {back} = true := by decide +kernel\n\n#print axioms {proof}"))
            joins.append(f"theorem {core.name(fixed)} : BlockedFromPrimes {core.literal(reversed(fixed))} :=\n"
                         f"  Fleet687.Weighted.blocked_of_transport {proof} {core.name(origin)}")
            used_links.add(id)
        elif children:
            for child in children:
                emit(child)
            joins.append(core.branch(fixed, node["prime"]))
        else:
            leaves.append(core.leaf(fixed, sorted(node["sites"])))
        active.remove(id)
        finished.add(id)
    for id in roots:
        emit(id)
    if (used_links != set(links) or len(leaves) != shared["weighted_leaves"]
            or len(joins) != shared["ordinary_joins"] + shared["aliases"]
            or len(finished) != shared["emitted"]):
        raise ValueError("shared proof traversal differs from its manifest")

    for m in plan["translations"]:
        source, dest = root_phase(m["source"]), root_phase(m["target"])
        joins.append(f"theorem {core.name(dest)} : BlockedFromPrimes {core.literal(reversed(dest))} :=\n"
                     f"  Fleet687.Weighted.blocked_of_transport "
                     f"Fleet687.Alignment{cutoff}.transfer_{m['source']}_{m['target']} {core.name(source)}")
    for b in range(3):
        joins.append(core.branch([(2,0),(3,b)],5))
    joins.append(core.branch([(2,0)],3))
    joins.append("theorem no_cover_from_primes : ¬ ∃ a : Nat → Nat, CoversFromPrimes a :=\n"
                 "  no_cover_of_even_profile blocked_p2r0")
    joins.append("#print axioms no_cover_from_primes")

    leaf_modules, transfer_modules, report = [], [], {}
    for i in range(0,len(leaves),core.LEAVES_PER_MODULE):
        name = f"Leaves{cutoff}_{i // core.LEAVES_PER_MODULE:02}"
        core.module(out,name,[f"Spec{cutoff}"],leaves[i:i+core.LEAVES_PER_MODULE])
        leaf_modules.append(name)
    per_module = 8
    for i in range(0,len(transfers),per_module):
        name = f"Shared{cutoff}_{i//per_module:03}"
        group = transfers[i:i+per_module]
        core.module(out,name,[f"Spec{cutoff}","Transport"],[proof for _,proof in group])
        transfer_modules.append(name)
        report[name] = [core.NAMESPACE+"."+theorem for theorem,_ in group]
    core.module(out,f"Cases{cutoff}",[f"Reflection{cutoff}",f"Alignment{cutoff}","Init.Data.Fin.Lemmas",
               *leaf_modules,*transfer_modules],joins)
    modules = [m for m in fixed_modules if m != f"Exact{cutoff}"]
    modules.extend([*leaf_modules,*transfer_modules,f"Cases{cutoff}",f"Exact{cutoff}"])
    (out/"modules.txt").write_text("\n".join(modules)+"\n",encoding="utf-8",newline="\n")
    audit_path.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")


if __name__ == "__main__":
    main()
