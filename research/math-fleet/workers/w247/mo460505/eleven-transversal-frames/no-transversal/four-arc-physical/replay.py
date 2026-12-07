"""Replay either solver on its exact canonical matrix IDs, or verify full native output."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("matrices", type=Path)
parser.add_argument("method", choices=["base","pruned"])
parser.add_argument("--result", type=Path)
args = parser.parse_args()
summary = json.loads((here/"summary.json").read_text())
lines = args.matrices.read_bytes()
assert hashlib.sha256(lines).hexdigest()==summary["matrix_stream_sha256"]
matrices = lines.decode().splitlines()
assert len(matrices)==463
csv_file = here/"physical.csv"
assert hashlib.sha256(csv_file.read_bytes()).hexdigest()==summary["csv_sha256"]
rows = list(csv.DictReader(csv_file.open()))
assert [int(row["matrix"]) for row in rows]==list(range(463))
counts = [row for row in rows if row["solver"]==args.method]
assert len(counts)==summary["solvers"][args.method]
if args.result:
    actual = [json.loads(line) for line in args.result.read_text().splitlines()]
    assert len(actual)==len(counts)
    for record, wanted in zip(actual,counts):
        assert record["index"]==int(wanted["matrix"]) and "blocks" not in record
        assert record["order"][:2]==[int(wanted["first"]),int(wanted["second"])]
        assert record["nodes"]==int(wanted["recursive_visits"])==sum(record["rows"])
        assert record["layers"]==[0]+[int(wanted["placed_"+k]) for k in ("one","two","three","four")]+[0,0]
    print("Verified",len(counts),args.method,"physical searches.")
else:
    for row in counts:
        i = int(row["matrix"])
        matrix = matrices[i].split("/")
        assert len(matrix)==6 and all(len(s)==13 for s in matrix)
        assert sum("3" not in s for s in matrix)==4
        print(i,6,13,row["first"],row["second"],*[int(d) for s in matrix for d in s])
