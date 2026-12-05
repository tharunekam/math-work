"""Create separately named Lean modules and an unconditional join for the original graph statement."""
import argparse
import hashlib
import json
from pathlib import Path


def extract(worker, output):
    manifest = json.loads((worker / "checker/seven-packet.json").read_bytes())
    root = manifest["original_step"] + ".R1"
    upper, target_number = manifest["original_step"].rsplit(".H", 1)
    inner = root + ".H4.R1"
    labels = {"distance 2": "two", "distance 3": "three", "distance 4": "four",
              "distance 5": "five", "distance six or greater": "far"}
    output.mkdir(parents=True, exist_ok=True)
    modules = []
    receipt = []
    for item in manifest["cases"]:
        original = (worker / item["source"]).read_bytes()
        if len(original) != item["bytes"] or hashlib.sha256(original).hexdigest() != item["sha256"]:
            raise ValueError(f"changed source: {item['path']}")
        if item["path"].startswith("reductions/"):
            name = "R_" + Path(item["path"]).stem.replace(".", "_")
            dest = output / "OMAReductions" / (name + ".lean")
            dest.parent.mkdir(exist_ok=True)
            dest.write_bytes(original)
            continue
        label = labels[item["role"]]
        module = "W402Leaf" + label.title()
        modules.append(module)
        support = "W402LeafSupport" + label.title()
        text = original.decode()
        old = "theorem OMA.solution :"
        new = f"namespace W402Final\n\ntheorem {label} :"
        if text.count(old) != 1 or support in text or "W402Final" in text:
            raise ValueError("ambiguous source renaming")
        renamed = text.replace("Erdos64BoundedCycles", support).replace(old, new)
        suffix = "\nend W402Final\n"
        encoded = (renamed + suffix).encode()
        recovered = encoded.decode().removesuffix(suffix).replace(new, old).replace(support, "Erdos64BoundedCycles")
        if recovered.encode() != original:
            raise ValueError("source renaming was not reversible")
        (output / (module + ".lean")).write_bytes(encoded)
        receipt.append({"source": item["path"], "original_sha256": item["sha256"],
                        "module": module, "replay_sha256": hashlib.sha256(encoded).hexdigest()})

    if len(modules) != 5:
        raise ValueError("expected exactly five closed leaves")
    bridge = (worker / "lean/SevenComposition.lean").read_bytes()
    (output / "SevenComposition.lean").write_bytes(bridge)
    target = "OMA.R_" + upper.replace(".", "_") + ".H" + target_number
    join = [*["import " + module for module in modules], "import SevenComposition", "",
            f"theorem OMA.solution : {target} :=",
            "  W402Final.from_five_leaves W402Final.two W402Final.three W402Final.four W402Final.five W402Final.far",
            "", "#print axioms OMA.solution", ""]
    (output / "W402ExactSeven.lean").write_text("\n".join(join))
    order = ["OMAReductions/R_" + x.replace(".", "_") for x in (root, inner)]
    (output / "modules.txt").write_text("\n".join([*order, "SevenComposition", *modules, "W402ExactSeven"]) + "\n")
    (output / "renaming.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    extract(args.worker.resolve(), args.output.resolve())
