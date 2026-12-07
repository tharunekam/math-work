"""Export verified 450-site residue trees as ordinary Lean declarations over WeightedCover."""
import argparse
import hashlib
import json
from pathlib import Path
from search import check_certificate, primes_to


def pairs(entries):
    return "[" + ", ".join(f"({a}, {b})" for a, b in entries) + "]"


def render(label, source, out, chunk_size=6):
    primes = primes_to(151)
    check_certificate(source, label)
    namespace = "Fleet687.Exact151"
    stem = "Cut151_" + label.replace("-", "_")
    names = {}
    leaves, joins = [], []

    def module(name, imports, declarations):
        lines = ["prelude", *("import " + dep for dep in imports), "", "namespace " + namespace,
                 "", "open Fleet687.Weighted", "", "set_option Elab.async false",
                 "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
        exports = []
        for declaration, body in declarations:
            lines.extend(body)
            lines.append("")
            if declaration:
                exports.append(namespace + "." + declaration)
        lines.extend(["end " + namespace, "", *("#print axioms " + name for name in exports), ""])
        namepath = out / (name + ".lean")
        raw = "\n".join(lines).encode()
        if namepath.exists() and raw != namepath.read_bytes():
            raise ValueError("conflicting generated module: " + name)
        namepath.write_bytes(raw)
        names[name] = {"sha256": hashlib.sha256(raw).hexdigest(), "exports": exports}

    module("Spec151", ["WeightedCover"], [(None, ["def spec : Spec := ⟨[" + ", ".join(map(str, primes)) + "], 450, 8⟩"])])

    def walk(tree, profile):
        suffix = "_".join(map(str, profile))
        declaration = "blocked_" + suffix
        fixed = pairs(reversed(list(zip(primes, profile))))
        typ = "theorem " + declaration + " : BlockedFromPrimes spec " + fixed + " :="
        if "children" not in tree:
            weight = tree["sites"]
            caps = []
            for p in primes[len(profile):]:
                masses = [0] * p
                for position, value in weight:
                    masses[position % p] += value
                caps.append((p, max(masses)))
            weights_name, caps_name = "weight_" + suffix, "caps_" + suffix
            leaves.append((declaration, [
                "private def " + weights_name + " : Profile := " + pairs(weight),
                "private def " + caps_name + " : Profile := " + pairs(caps), typ,
                f"  blockedFromPrimes_of_leaf (spec := spec) {fixed} {weights_name} {caps_name}",
                f"    (leafOK_of_bucketOK (spec := spec) {fixed} {weights_name} {caps_name} (by decide +kernel))"
            ]))
        else:
            p = primes[len(profile)]
            if p != tree["prime"] or len(tree["children"]) != p:
                raise ValueError("unexpected split")
            children = [walk(child, [*profile, r]) for r, child in enumerate(tree["children"])]
            term = "(fun i : Fin 0 => Fin.elim0 i)"
            for child in reversed(children):
                term = "(Fin.cases " + child + " " + term + ")"
            joins.append((declaration, [typ, f"  blockedFromPrimes_of_all_residues {fixed} {p} (by decide)",
                                        "    " + term]))
        return declaration

    root = walk(source["tree"], source["profile"])
    imports = []
    for i in range(0, len(leaves), chunk_size):
        name = stem + "_L" + f"{i // chunk_size:04d}"
        module(name, ["Spec151"], leaves[i:i+chunk_size])
        imports.append(name)
    module(stem + "_Root", ["Init.Data.Fin.Lemmas", *imports], joins)
    return names, namespace + "." + root


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path, help="directory containing complete class certificates")
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    complete = {}
    modules = {}
    for path in sorted(args.directory.glob("*.json")):
        if path.stem in {"manifest", "lean-source-contract"}:
            continue
        seen, root = render(path.stem, json.loads(path.read_bytes()), args.out)
        for name, row in seen.items():
            if name in modules and modules[name] != row:
                raise ValueError("incompatible generated modules")
            modules[name] = row
        complete[path.stem] = root
    (args.out / "contract.json").write_text(json.dumps({"roots": complete,"modules": modules},
                                                       sort_keys=True, indent=2) + "\n")
    print(f"Exported {len(complete)} certified source classes in {len(modules)} Lean modules.")


if __name__ == "__main__":
    main()
