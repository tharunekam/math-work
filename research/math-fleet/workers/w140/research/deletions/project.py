"""Generate and check the W140 deletion theorem using W126's pinned generic geometry modules."""

import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import shutil


HERE = Path(__file__).resolve().parent
PINNED = {
    "PlanarSupport.lean": "33741f4e1f6f16819830c88401e46992bf42c94c1bf7ef7026ceb1b484fc107d",
    "TriangleBridge.lean": "4714530b12d572edc28c6133f3c043c797656e2bf245f615bc09b122fe00cc26",
    "PlanarDeck.lean": "2b52de1da69872f6a94351dbe3d6d3a65099f7c969d5ef0347fd5643901d12ad",
    "generate_modules.py": "ff2ee451ab010655708013f607879759bef48ca2b7962f02e65d13353cf8532e",
    "check_modules.py": "0eb9608a296435583eba48370572e29b76e271445bdef7b8e820bd845985a201",
}


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main(args):
    base = args.generic.resolve()
    project = args.project.resolve()
    for name, h in PINNED.items():
        if sha256((base / name).read_bytes()).hexdigest() != h:
            raise ValueError("Different W126 geometry dependency: " + name)
    project.mkdir(parents=True, exist_ok=True)
    witnesses = (HERE / "four-families.json").read_bytes()
    if sha256(witnesses).hexdigest() != "6e3cf740f5396178d17a18f6c4dc2f8cd1ec1aafc17b1bd58780588f24cc4ce5":
        raise ValueError("Coordinate fixture changed")
    order = load(base / "generate_modules.py").build(project, json.loads(witnesses))
    if order.pop() != "Sharpness":
        raise ValueError("Unexpected generic theorem layout")
    (project / "Sharpness.lean").unlink()
    lower = "W140DeletionLower"
    cover = "W140DeletionCover"
    final = "W140FourFamilies"
    for name in (*order[:3], lower, cover, final):
        source = (base if name in order[:3] else HERE) / (name + ".lean")
        shutil.copyfile(source, project / source.name)
    order = [*order[:3], lower, *order[3:], cover, final]
    if len(order) != 238 or len(set(order)) != len(order):
        raise ValueError("Unexpected W140 proof graph")
    (project / "order.txt").write_text("\n".join(order) + "\n")
    if args.result is None:
        return
    result = args.result.resolve()
    load(base / "check_modules.py").verify(base, project, result)
    rows = json.loads((result / "modules.json").read_bytes())
    if [r["module"] for r in rows] != order or any(r["exit"] or "olean_sha256" not in r for r in rows):
        raise ValueError("Incomplete module graph")
    for module, theorem in [(lower, "threeFamiliesCannotCover"), (final, "exactlyFourFamilies")]:
        events = [json.loads(line) for line in (result / (module + ".stdout")).read_text().splitlines()]
        if len(events) != 1 or events[0]["severity"] != "information":
            raise ValueError("Missing exact axiom report for " + module)
        text = events[0]["data"].strip()
        expected = "'W140Deletions." + theorem + "' depends on axioms: ["
        if not text.startswith(expected) or not text.endswith("]"):
            raise ValueError("Unexpected axiom report " + text)
        axioms = {s.strip() for s in text[len(expected):-1].split(",")}
        if axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axioms in " + text)
    (result / "terminal.json").write_text(json.dumps({
        "theorem": "W140Deletions.exactlyFourFamilies",
        "module_count": len(rows), "kernel_report": text,
        "warnings": 0, "errors": 0, "source_sha256": rows[-1]["source_sha256"],
        "olean_sha256": rows[-1]["olean_sha256"],
    }, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generic", type=Path)
    parser.add_argument("project", type=Path)
    parser.add_argument("--result", type=Path)
    main(parser.parse_args())
