"""Check the fifteen symmetry transfers and their exact donor simplex modules."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TEN = HERE.parent
sys.path.insert(0, str(TEN / "lean"))

from kernel import RESULT, digest, main as check_modules


def root_points(simplex, vertices):
    words = [sum((256 * x) << (14 * j) for j, x in enumerate(vertices[k])) for k in simplex]
    return "private def w0 : Array ℕ := #[" + ", ".join(map(str, words)) + "]"


def donor_ids(node):
    if "children" in node:
        return set.union(*(donor_ids(child) for child in node["children"]))
    return {node["source"]}


def main():
    subprocess.run([sys.executable, str(TEN / "verify_symmetry_cover.py")], check=True)
    symmetry = json.loads((TEN / "symmetry-cover.json").read_text())
    poly = json.loads((TEN / "polytope.json").read_text())
    tri = json.loads((TEN / "triangulation.json").read_text())["simplices"]
    original = TEN / "checkpoint-2.json"
    out = RESULT / "sources"
    out.mkdir(exist_ok=True)
    roots = symmetry["cells"]
    if len(roots) != 15 or poly["scale"] != 60:
        raise ValueError("unexpected symmetry input")
    donors = set.union(*(donor_ids(tree) for tree in roots.values()))
    if len(donors) != 18 or donors.intersection(map(int, roots)):
        raise ValueError("unexpected donor list")
    sources = {"TenSymmetry": HERE / "TenSymmetry.lean"}
    records = {}
    for i in sorted(donors):
        name = f"Root{i}"
        dest = out / (name + ".lean")
        cmd = ["node", str(TEN / "lean/emit.cjs"), str(original), str(i), str(dest)]
        row = json.loads(subprocess.check_output(cmd, text=True))
        if row["simplex"] != i:
            raise ValueError(f"incorrect donor {i}")
        records[i] = dict(row, source_sha256=digest(dest))
        sources[name] = dest
    for key, tree in sorted(roots.items(), key=lambda pair: int(pair[0])):
        name = "Root" + key
        path = HERE / (name + ".lean")
        lines = path.read_text().splitlines()
        if root_points(tri[int(key)], poly["vertices"]) not in lines:
            raise ValueError(f"root does not match triangulation at {key}")
        imports = {int(line.removeprefix("import Root")) for line in lines if line.startswith("import Root")}
        if imports != donor_ids(tree):
            raise ValueError(f"incorrect theorem dependencies at {key}")
        sources[name] = path
        records[key] = dict(source_sha256=digest(path), donors=sorted(imports))
    (RESULT / "symmetry.json").write_text(json.dumps(records, indent=2) + "\n")
    check_modules(sources)


if __name__ == "__main__":
    main()
