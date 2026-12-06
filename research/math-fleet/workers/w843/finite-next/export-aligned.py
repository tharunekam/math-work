"""Emit the source-domain cutoff proof and its checked transports.

The canonical Spec, Reflection, Witness and Exact modules are the original exact
exporter's output. Only the finite no-cover tree is replaced.
"""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import shutil
import sys

SOURCE = Path(__file__).resolve().parent
OLD = SOURCE.parent / "exact61"


def read_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def main():
    baseline, compact, out = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
    manifest = json.loads((compact / "aligned-manifest.json").read_bytes())
    plan = json.loads((compact.parent / "alignment.json").read_bytes())
    cutoff, width = plan["cutoff"], plan["length"]
    if (cutoff, width) != (manifest["cutoff"], manifest["length"]):
        raise ValueError("unexpected alignment family")
    original = json.loads((compact.parent / f"verified{cutoff}-bigint.json").read_bytes())
    core = read_module("leaf_exporter", OLD / "export_lean.py")
    core.NAMESPACE, core.LENGTH, core.PRIMES = f"Fleet687.Exact{cutoff}", width, tuple(original["primes"])
    out.mkdir(parents=True)
    for module in ("WeightedCover", f"Spec{cutoff}", f"Reflection{cutoff}", f"Witness{cutoff}", f"Exact{cutoff}"):
        shutil.copyfile(baseline / (module + ".lean"), out / (module + ".lean"))
    for module in ("Transport", f"Alignment{cutoff}"):
        shutil.copyfile(SOURCE / (module + ".lean"), out / (module + ".lean"))
    leaves, joins = [], []

    def fixed(key):
        return [(2, 0), (3, int(key[0])), (5, int(key[1]))]

    if [r["label"] for r in manifest["representatives"]] != plan["representatives"]:
        raise ValueError("missing source representative")
    for entry in manifest["representatives"]:
        label = entry["label"]
        raw = (compact / "profiles" / (label + ".json")).read_bytes()
        if len(raw) != entry["bytes"] or sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("compact source changed")
        row = json.loads(raw)
        if row["profile"] != [r for p, r in fixed(label)]:
            raise ValueError("compact source identity differs")
        before = len(leaves)
        core.visit(row["tree"], fixed(label), leaves, joins)
        if len(leaves) - before != entry["leaves"]:
            raise ValueError("compressed source leaf count differs")
    if len(leaves) != manifest["explicit_leaves"]:
        raise ValueError("source partition differs")
    for item in plan["translations"]:
        origin, target = item["source"], item["target"]
        src, dst = fixed(origin), fixed(target)
        joins.append(f"theorem {core.name(dst)} : BlockedFromPrimes {core.literal(reversed(dst))} :=\n"
                     f"  Fleet687.Weighted.blocked_of_transport "
                     f"Fleet687.Alignment{cutoff}.transfer_{origin}_{target} {core.name(src)}")
    for b in range(3):
        joins.append(core.branch([(2, 0), (3, b)], 5))
    joins.append(core.branch([(2, 0)], 3))
    joins.append("theorem no_cover_from_primes : ¬ ∃ a : Nat → Nat, CoversFromPrimes a :=\n"
                 "  no_cover_of_even_profile blocked_p2r0")
    joins.append("#print axioms no_cover_from_primes")
    leaf_modules = []
    for i in range(0, len(leaves), core.LEAVES_PER_MODULE):
        mod = f"Leaves{cutoff}_" + str(i // core.LEAVES_PER_MODULE).zfill(2)
        core.module(out, mod, [f"Spec{cutoff}"], leaves[i:i + core.LEAVES_PER_MODULE])
        leaf_modules.append(mod)
    core.module(out, f"Cases{cutoff}", [f"Reflection{cutoff}", f"Alignment{cutoff}", "Init.Data.Fin.Lemmas", *leaf_modules], joins)
    modules = ["WeightedCover", "Transport", f"Alignment{cutoff}", f"Spec{cutoff}", f"Reflection{cutoff}",
               f"Witness{cutoff}", *leaf_modules, f"Cases{cutoff}", f"Exact{cutoff}"]
    (out / "modules.txt").write_text("\n".join(modules) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
