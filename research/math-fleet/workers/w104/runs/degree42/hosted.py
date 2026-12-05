"""Rebuild the degree-42 census from exact proper-subfield tables on hosted runners."""
import argparse
import csv
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "quadratic-census"
MODELS = {6: "0x3", 14: "0x2b", 21: "0x5"}
SHARDS = 9


def run(*args, stdout=None):
    subprocess.run([str(value) for value in args], stdout=stdout, check=True)


def build(out, name):
    executable = out / name
    run("c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
        SRC / (name + ".cpp"), "-o", executable)
    return executable


def rows(path):
    with path.open(newline="") as source:
        return list(csv.DictReader(source))


def write_rows(path, data, fields):
    with path.open("w", newline="") as destination:
        writer = csv.DictWriter(destination, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


def base(out):
    sieve = build(out, "subfield_sieve")
    for degree, model in MODELS.items():
        full = out / f"full{degree}.csv"
        with full.open("w") as destination:
            run(sieve, degree, model, stdout=destination)
        run(sys.executable, SRC / "check_base.py", degree, model, full)
        table = rows(full)
        survivors = [row for row in table if int(row["uniformity_or_lower_bound"]) <= 4]
        if degree == 21:
            assert len(table) == 84672 and len(survivors) == 27
        write_rows(out / f"base{degree}.csv", survivors, table[0].keys())


def sweep(out, inputs, index):
    assert index in range(SHARDS)
    survivors = rows(inputs / "base21.csv")
    assert len(survivors) == 27 and len({r["d"] for r in survivors}) == 27
    selected = survivors[3*index:3*index+3]
    write_rows(out / "selected.csv", selected, survivors[0].keys())
    gen = build(out, "two_slice")
    verifier = build(out, "replay")
    run(sys.executable, SRC / "stream_projection.py", 21, MODELS[21], "auto",
        out / "selected.csv", gen, verifier, out,
        "--projection", 6, inputs / "base6.csv",
        "--projection", 14, inputs / "base14.csv")


def finish(out, inputs):
    expected = {int(r["d"]) for r in rows(inputs / "degree42-bases" / "base21.csv")}
    covered, survivor_keys, surviving_rows = set(), set(), []
    count = 0
    reports = []
    for index in range(SHARDS):
        folder = inputs / f"degree42-part-{index}"
        selected = {int(r["d"]) for r in rows(folder / "selected.csv")}
        report = json.loads((folder / "stream-result.json").read_text())
        assert len(selected) == 3 and selected.isdisjoint(covered)
        assert set(map(int, report["counts_per_base"])) <= selected
        covered |= selected
        count += report["normalized_rows"]
        reports.append(report)
        with (folder / "survivors.csv").open(newline="") as source:
            table = csv.DictReader(source)
            fields = table.fieldnames
            for row in table:
                key = int(row["subfield"]), int(row["torus"])
                assert key[0] in selected and key not in survivor_keys
                survivor_keys.add(key)
                surviving_rows.append(row)
    assert expected == covered and len(covered) == 27 and count == 536382
    write_rows(out / "survivors.csv", surviving_rows, fields)
    with (out / "residual.tsv").open("w") as destination:
        run(sys.executable, SRC / "nonstandard.py", 21, out / "survivors.csv", stdout=destination)
    residual = (out / "residual.tsv").read_text().splitlines()
    assert len(survivor_keys) - len(residual) == 25
    print(f"projected_orbits={count} survivors={len(survivor_keys)} residual={len(residual)}", flush=True)
    print("\n".join(residual), flush=True)
    solver = build(out, "norm_collision")
    with (out / "final.csv").open("w") as destination:
        run(solver, 21, MODELS[21], out / "residual.tsv", stdout=destination)
    with (HERE / "cubic-certificate.csv").open() as source, (out / "final.csv").open("a") as dest:
        reader = csv.DictReader(source)
        writer = csv.DictWriter(dest, fieldnames=reader.fieldnames, lineterminator="\n")
        writer.writerows(reader)
    run(sys.executable, SRC / "check_final.py", 21, MODELS[21], out / "residual.tsv", out / "final.csv")
    print((out / "final.csv").read_text(), flush=True)
    result = {"degree": 42, "orbit_count": 25, "proper_subfield_positive_classes": 27,
              "projected_orbits": count, "slice_survivors": len(survivor_keys),
              "final_nonstandard": len(residual), "shards": reports}
    (out / "RESULT.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("base", "sweep", "finish"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--index", type=int)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.mode == "base":
        base(out)
    elif args.mode == "sweep":
        sweep(out, args.inputs, args.index)
    else:
        finish(out, args.inputs)
