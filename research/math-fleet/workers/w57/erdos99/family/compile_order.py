"""Order only the transitive worker and pinned planar prerequisites for the independent free-site theorem."""
from graphlib import TopologicalSorter
from pathlib import Path
import sys

source, prior = map(Path, sys.argv[1:])
roots = {p.stem for p in (source / "family").glob("W57*.lean")}
worker = {}
for folder in ("family", "lean", "row"):
    for path in (source / folder).glob("W57*.lean"):
        if path.stem in worker:
            raise SystemExit(f"Duplicate worker module {path.stem}")
        worker[path.stem] = path
worker["OMAReductions.R_Erdos99_erdos_99_R2"] = source / "prerequisites/Erdos99.erdos_99.R2.lean"
pending = sorted(roots)
dependencies = {}
paths = {}
while pending:
    name = pending.pop()
    if name in paths:
        continue
    path = worker.get(name, prior / "SRC" / (name.replace(".", "/") + ".lean"))
    if not path.is_file():
        raise SystemExit(f"Missing source for {name}")
    dependencies[name] = sorted({
        ref for line in path.read_text().splitlines() if line.startswith("import ")
        for ref in line.split()[1:] if ref.startswith(("W57", "Reduction.", "SkeletonChain.", "OMAReductions."))
    })
    paths[name] = path
    pending.extend(dependencies[name])
order = list(TopologicalSorter(dependencies).static_order())
for name in order:
    print(f"{name}\t{paths[name]}")
