#!/usr/bin/env python3
"""Stage the ordinary module entry point for the finite29-edge result.

The published EndpointQuotient module contains EndpointAndFold, including
four_colours_fold. It is not the shorter historical local core extract.
This stage preserves that actual interface and changes only its unused
upstream reduction import to explicit direct Mathlib/Init dependencies.
No theorem body, type, numerical table or proof term is changed.
"""
import argparse
import hashlib
import json
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    audit = Path("w868/ci/entrypoint-audit")
    published = json.loads((audit / "upper-published-sources.json").read_text())
    baseline = {Path(row["remote_path"]).stem: row for row in published["sources"]}
    graphs = json.loads(Path("w868/r2/nine-mask-graph-source-manifest.json").read_text())
    graph_names = [Path(row["path"]).stem for row in graphs["sources"]]
    graph_by_name = {Path(row["path"]).stem: row for row in graphs["sources"]}
    order = graph_names + ["FoldRefutation", "NonfoldData", "EndpointQuotient", "NonfoldWitness",
                           "NonfoldingLowerReduction", "ExactTwentyNine"]
    destination = args.output / "W868Draft"
    destination.mkdir(parents=True, exist_ok=True)
    rows = []
    for name in order:
        row = graph_by_name[name] if name in graph_names else baseline[name]
        source = Path(row["path"])
        original = source.read_bytes()
        if digest(original) != row["sha256"]:
            raise ValueError("Source differs from audited bytes: " + str(source))
        text = original.decode()
        transforms = []
        if name == "EndpointQuotient":
            old = "import OMAReductions.R_Erdos595_erdos_595_R2\n"
            if not text.startswith(old) or "theorem four_colours_fold" not in text:
                raise ValueError("Wrong published EndpointQuotient module")
            replacement = "\n".join([
                "import Mathlib.Combinatorics.SimpleGraph.Clique",
                "import Mathlib.Data.Fintype.EquivFin",
                "import Mathlib.Data.Fin.VecNotation",
                "import Mathlib.Tactic.Choose",
                "import Mathlib.Tactic.ByContra",
            ]) + "\n"
            text = replacement + text[len(old):]
            transforms.append("Replace unused OMAReductions.R_Erdos595_erdos_595_R2 import with explicit direct dependencies; remainder byte-identical")
        target = destination / (name + ".lean")
        target.write_text(text)
        prints = [line.removeprefix("#print axioms ") for line in text.splitlines()
                  if line.startswith("#print axioms ")]
        imports = []
        for line in text.splitlines():
            if line.startswith(("import ", "public import ")):
                imports.append(line.split("import ", 1)[1])
        rows.append({"module": "W868Draft." + name, "source": str(source),
                     "source_sha256": digest(original), "staged_source": str(target),
                     "staged_sha256": digest(text.encode()), "transforms": transforms,
                     "imports": imports, "expected_declarations": prints})
    available = {row["module"] for row in rows}
    missing = {i for row in rows for i in row["imports"] if i.startswith("W868Draft.") and i not in available}
    if missing:
        raise ValueError("Incomplete ordinary module closure: " + str(sorted(missing)))
    manifest = {"entrypoints": ["W868Draft.ExactTwentyNine", "W868Draft.NineMaskGraph"], "upper_source_commit": published["commit"],
                "generator": str(Path(__file__)), "generator_sha256": digest(Path(__file__).read_bytes()),
                "scope": "Normal-import candidate awaiting strict pinned replay. The existing minima theorem remains conditional until both complete finite catalogues are imported.",
                "module_build_order": order, "modules": rows}
    target = args.output / "normal-entrypoint.sources.json"
    target.write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"manifest": str(target), "sha256": digest(target.read_bytes()),
                      "modules": len(rows), "proof_body_changes": 0,
                      "endpoint_sha256": next(row["staged_sha256"] for row in rows if row["module"].endswith("EndpointQuotient"))}))


if __name__ == "__main__":
    main()
