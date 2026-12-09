"""Order only the transitive worker and pinned planar prerequisites for the exterior proof."""
from graphlib import TopologicalSorter
from pathlib import Path
import sys

source, prior, upstream = map(Path, sys.argv[1:])
# Published reductions are stored by exact catalog ID, not Lean import name.
published = {
    "OMAReductions.R_Erdos99_erdos_99_R2":
        upstream / "reductions" / "Erdos99.erdos_99.R2.lean",
}
roots = {p.stem for p in (source / "outer").glob("W57*.lean")}
worker = {}
for folder in ("outer", "lean", "row"):
    for path in (source / folder).glob("W57*.lean"):
        if path.stem in worker:
            raise SystemExit(f"Duplicate worker module {path.stem}")
        worker[path.stem] = path
pending = sorted(roots)
dependencies = {}
paths = {}
while pending:
    name = pending.pop()
    if name in paths:
        continue
    path = worker.get(name, published.get(name, prior / "SRC" / (name.replace(".", "/") + ".lean")))
    if not path.is_file():
        raise SystemExit(f"Missing source for {name}")
    dependencies[name] = sorted({
        ref for line in path.read_text().splitlines() if line.startswith("import ")
        for ref in line.split()[1:] if ref.startswith(("W57", "Reduction.", "SkeletonChain.", "OMAReductions."))
    })
    paths[name] = path
    pending.extend(dependencies[name])
order = list(TopologicalSorter(dependencies).static_order())
for name in sorted(order, key=lambda n: n in worker):
    print(f"{name}\t{paths[name]}")
