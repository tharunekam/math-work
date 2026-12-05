"""Generate and check the three coordinate families with immutable W126 and W140 sources."""
from pathlib import Path
import argparse
import importlib.util
import json
import re
import shutil

HERE = Path(__file__).resolve().parent


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def generate(generic, convex, project):
    families = json.loads((HERE / "three-families.json").read_bytes())
    assert [r["holes"] for r in families] == [list(range(7)), [7], list(range(8, 16))]
    order = load(generic / "generate_modules.py").build(project, families)
    assert order.pop() == "Sharpness"
    (project / "Sharpness.lean").unlink()
    for name in list(order):
        if re.fullmatch(r"F[012]HullPart[0-9]+", name):
            (project / (name + ".lean")).unlink()
            order.remove(name)
    for i in range(3):
        file = project / f"Family{i}.lean"
        source = file.read_text()
        source, n = re.subn(r"^import F[0-2]HullPart[0-9]+$", "import W140ConvexSix", source, flags=re.M)
        assert n == 1
        source, n = re.subn(r"allInterior subset[0-2]Hull[0-9]+", f"W140Convex.noConvexSix_of_realizes realized{i}", source)
        assert n == 1
        file.write_text(source)
    for name in ("W140ConvexMiddle", "W140ConvexSix"):
        shutil.copyfile(convex / (name + ".lean"), project / (name + ".lean"))
    for name in ("W246Lower", "W246Optimal"):
        shutil.copyfile(HERE / (name + ".lean"), project / (name + ".lean"))
    order = [*order[:3], "W140ConvexMiddle", "W140ConvexSix", "W246Lower", *order[3:], "W246Optimal"]
    assert len(set(order)) == len(order)
    (project / "order.txt").write_text("\n".join(order) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["generic", "convex", "project", "result"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    args.project.mkdir(exist_ok=True)
    generate(args.generic, args.convex, args.project)
    load(args.generic / "check_modules.py").verify(args.generic.resolve(), args.project.resolve(), args.result.resolve())
    for name, theorem in [("W246Lower", "twoFamiliesCannotCover"), ("W246Optimal", "exactlyThreeFamilies")]:
        lines = (args.result / (name + ".stdout")).read_text().splitlines()
        messages = [json.loads(line) for line in lines if line]
        assert len(messages) == 1 and messages[0]["severity"] == "information"
        text = messages[0]["data"].strip()
        assert text.startswith("'W246Deletions." + theorem + "' depends on axioms: [") and text.endswith("]")
        axioms = {s.strip() for s in text.split("[", 1)[1][:-1].split(",")}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}
    print(text)


if __name__ == "__main__":
    main()
