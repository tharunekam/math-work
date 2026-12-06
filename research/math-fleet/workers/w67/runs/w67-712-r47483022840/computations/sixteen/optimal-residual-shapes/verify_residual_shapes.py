"""Rebuild the finite residual census from ordinary words and direct row witnesses."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, stdin, stdout):
    with stdin.open("rb") as source, stdout.open("wb") as target:
        subprocess.run(args, stdin=source, stdout=target, check=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ordinary_roster_directory", type=Path)
    parser.add_argument("output_directory", type=Path)
    opts = parser.parse_args()
    base = Path(__file__).resolve().parent
    out = opts.output_directory.resolve()
    out.mkdir(parents=True, exist_ok=True)
    roster = opts.ordinary_roster_directory.resolve()
    report = {"sources_sha256": {}, "input_sha256": {}, "tiers": {}}
    with tempfile.TemporaryDirectory() as work:
        executables = {}
        for name in ("independent_partition", "enumerate_residual_rows", "blank_matching"):
            source = base / (name + ".cpp")
            report["sources_sha256"][source.name] = digest(source)
            executables[name] = str(Path(work) / name)
            subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra",
                            str(source), "-o", executables[name]], check=True)
        for label, n, target, expected in (("219-66", 14, 66, 1833), ("273-76", 15, 76, 105)):
            word = roster / (label + ".txt")
            witness = roster / (label + ".rows.tsv")
            report["input_sha256"][word.name] = digest(word)
            report["input_sha256"][witness.name] = digest(witness)
            partitions = out / ("global-partition-" + label + ".txt")
            rows = out / ("all-rows-" + label + ".tsv")
            cuts = out / ("blank-matching-" + label + ".tsv")
            run([executables["independent_partition"], str(n)], word, partitions)
            cmd = [executables["enumerate_residual_rows"], str(n), str(target)]
            if label == "273-76":
                cmd.append(str(out / "273-76-all-orientations.tsv"))
            run(cmd, word, rows)
            with cuts.open("wb") as dest:
                subprocess.run([executables["blank_matching"],str(n),str(word),str(witness)],
                               stdout=dest, check=True)
            with rows.open() as f:
                records = list(csv.DictReader(f, delimiter="\t"))
            assert len(records) == expected and all(int(v["orientations"]) > 0 for v in records)
            sums = {k: sum(int(v[k]) for v in records) for k in records[0] if k != "class"}
            assert sums["orientations"] == sums["all_holes_wedges"] == sums["expected_profile"]
            assert sums["all_blank_triangles_holes"] == sums["orientations"]
            if label == "273-76":
                assert sums["orientations"] == sums["three_near_complete_blocks"] == sums["reconstructed_from_forks_and_blank_triangles"]
                assert len((out / "273-76-all-orientations.tsv").read_text().splitlines()) == sums["orientations"]
            with cuts.open() as f:
                checked = list(csv.DictReader(f, delimiter="\t"))
            assert len(checked) == expected and all(r["blank_wedges"] == r["exceptional"] for r in checked)
            report["tiers"][label] = {"classes": expected, "totals": sums, "matching_extra":
                sum(int(r["matching_gain"]) for r in checked)}
        word = roster / "ordinary273.txt"
        report["input_sha256"][word.name] = digest(word)
        run([executables["independent_partition"], "15"], word, out / "global-partition-273.txt")
    report["output_sha256"] = {p.name: digest(p) for p in sorted(out.iterdir())
        if p.is_file() and p.name != "shape-receipt.json"}
    (out / "shape-receipt.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
