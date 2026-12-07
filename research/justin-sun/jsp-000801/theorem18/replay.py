"""Replay independent mathematics and complete fixed-threshold computations."""
from argparse import ArgumentParser
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="fresh replay directory")
    parser.add_argument("--independent-only", action="store_true")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "OPENBLAS_NUM_THREADS": "1", "PYTHONDONTWRITEBYTECODE": "1"}

    def run(name, argv, cwd=ROOT):
        with (out / (name + ".log")).open("w") as report:
            subprocess.run([str(a) for a in argv], cwd=cwd, env=env, stdout=report, check=True)

    def compile(name, source):
        target = out / name
        run(name + "-compile", [os.environ.get("CXX", "c++"), "-std=c++20", "-O2", source, "-o", target])
        return target

    def same(a, b):
        if a.read_bytes() != b.read_bytes():
            raise SystemExit(f"Replay bytes differ: {a} and {b}")

    flat = ROOT / "strategy/flat_review"
    run("independent-flats", [compile("flat-check", flat/"flat_review.cpp"), out])
    for rank in [1, 2, 3]:
        fname = f"rank{rank}_rows.tsv"
        same(out/fname, flat/fname)
    run("compare-flats", [sys.executable, flat/"compare_flat_lists.py", ROOT/"theory"])
    run("independent-rank4", [compile("rank4-check",flat/"rank4_review.cpp")])
    if "rank4_dissociated_bases=8474" not in (out/"independent-rank4.log").read_text() or "found=0" not in (out/"independent-rank4.log").read_text():
        raise SystemExit("Independent rank-four conclusion was unexpected")
    menu = ROOT/"menu-coverage-review"
    binary=compile("chambers",menu/"chambers.cpp")
    for rank in [1, 2]:
        same(out/f"rank{rank}_rows.tsv",menu/f"rank{rank}_rows.tsv")
        path=out/f"menu-rank{rank}.json"
        run(f"independent-menus-{rank}", [sys.executable, menu/"enumerate.py",rank,out/f"rank{rank}_rows.tsv",binary,path,"--expected",menu/f"expected{rank}.json"])
        same(path, menu/f"actual{rank}.json")
    run("independent-menus-3", [sys.executable,ROOT/"review/verify_rank3_menus.py"])
    r=json.loads((out/"independent-menus-3.log").read_text())
    assert r["flats_checked"]==19346 and r["eligible_menus"]==6 and r["every_selected_menu_matches"]
    run("independent-rank0", [sys.executable,ROOT/"theory-review/verify.py"])
    run("independent-fixed-menus", [sys.executable,ROOT/"fixed-menu-review/check.py"])
    for name, count in [("independent-rank0",15),("independent-fixed-menus",312)]:
        rows=[json.loads(line) for line in (out/(name+".log")).read_text().splitlines()]
        assert len(rows)==count and all(x.get("verified",x.get("valid",True)) for x in rows)
    if not args.independent_only:
        rank0=out/"producer-rank0";shutil.copytree(ROOT/"theory/five-span",rank0)
        run("producer-rank0", [sys.executable,rank0/"central5_solve.py"])
        for f in (ROOT/"theory/five-span/certificates").glob("case*.json"):
            same(f,rank0/"certificates"/f.name)
        destination=out/"producer-ranks123"
        run("producer-ranks123", [sys.executable,ROOT/"theory/reproduce_labels.py","--out",destination])
        regen=destination/"jsp801/theory"
        for entry in json.loads((ROOT/"theory/portable-replay-checksums.json").read_text()):
            same(regen/entry["path"],ROOT/"theory"/entry["path"])
        run("producer-rank4", [compile("producer-small-basis",ROOT/"theory/rank4/small_basis.cpp"),18])
        same(out/"producer-rank4.log",ROOT/"theory/rank4/results18.txt")
    print("PASS: every 18 distinct positive odd integers contain a dissociated six-set.")


if __name__ == "__main__":
    main()
