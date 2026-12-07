"""Verify the repaired 274/518 registered implication and simultaneous physical dissection."""
import json

from verify_seven_panel_boards import COMBINATORS, CROSS, GEOMETRY, RESULTS, WORK
from verify_seven_panel_boards import check, environment_with_tables, pinned

def main():
    env = environment_with_tables()
    cross_name, cross_path, cross_blob = COMBINATORS[0]
    check(cross_name, pinned(WORK / cross_path, cross_blob), env)
    groups = [
        ("Side274", GEOMETRY.parent / "Side274.lean", "f87c77c1412f5f41d60c89f58744578dda4aa464",
         ["W101.Side274.tiles", "W101.Side274.finish"]),
        ("SimultaneousRefinements", WORK / CROSS / "SimultaneousRefinements.lean", "e2b421cd4670f1c110480c139ba4c039fc67ef5c",
         ["W101.CrossSquares.RectPacking.refineAll", "W101.CrossSquares.RectPacking.refineDisjoint"]),
    ]
    failures = []
    for name, path, blob, declarations in groups:
        try:
            check(name, pinned(path, blob), env, declarations)
        except Exception as exc:
            failures.append(str(exc))
    (RESULTS / "descendant-failures.json").write_text(json.dumps(failures, indent=2))
    if failures:
        raise RuntimeError("\n".join(failures))

if __name__ == "__main__":
    main()
