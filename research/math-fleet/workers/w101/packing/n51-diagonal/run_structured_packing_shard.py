"""Run one exact W101 packing investigation on a bounded native runner."""
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys

KIND, INDEX, DEST = sys.argv[1], int(sys.argv[2]), pathlib.Path(sys.argv[3])
HERE = pathlib.Path(__file__).resolve().parent
DEST.mkdir(parents=True, exist_ok=True)


def build(name):
    program = DEST / name
    subprocess.run(["g++", "-std=c++20", "-O3", "-pipe", str(HERE / (name + ".cpp")), "-o", str(program)], check=True)
    return str(program)


def execute(program, args=(), input_text=""):
    return subprocess.check_output([program, *map(str, args)], input=input_text, text=True)


def fixture(program):
    check = execute(program, ["--compact"], "16 7 1000000 2 3 3 4 4 5 5 6 6 7 7 8 9 10\n6 2 1000000 2 3 5 6\n").splitlines()
    assert check[0].startswith("witness ") and check[1].startswith("excluded "), check
    return check


def triples(program):
    cases = [(i, j, k) for i in range(1, 52, 2) for j in range(i + 1, 52, 2) for k in range(j + 1, 52, 2)]
    selected = cases[INDEX::8]
    for start in range(0, len(selected), 12):
        batch = selected[start:start + 12]
        rows = [f"{sum(1 << (k-1) for k in t):x} {s} {b} 500000"
                for t in batch for s, b in ((96, 194), (114, 184), (126, 176))]
        answer = execute(program, input_text="\n".join(rows) + "\n")
        assert sum(row.startswith("case ") for row in answer.splitlines()) == len(rows)
        yield {"triples": batch, "stdout": answer}


def residual(program):
    for shard in range(INDEX, 64, 4):
        args = ["7ff3cf3cf3030", 130, 144, 100000, shard, 64]
        answer = execute(program, args)
        assert answer.splitlines()[-1].startswith("summary ")
        yield {"args": args, "stdout": answer}


def projection(program):
    mask = 0x7ff3cf3cf3030
    labels = [k for k in range(1, 52) if mask >> (k-1) & 1]
    row = f"194 {len(labels)} 6500000 " + " ".join(f"{k} {k+1}" for k in labels) + "\n"
    for shard in range(INDEX, 16, 2):
        args = ["--compact", shard, 16]
        yield {"args": args, "input": row, "stdout": execute(program, args, row)}


axis = build("axis_sweep")
base = {"source": os.environ["W101_SOURCE"], "compiler": execute("g++", ["--version"]).splitlines()[0],
        "kind": KIND, "index": INDEX, "axis_fixtures": fixture(axis)}
if KIND == "triples":
    out = triples(build("n51_three_singletons"))
elif KIND == "residual":
    program = build("two_residual_oblong_squares")
    if INDEX == 0:
        check = execute(program, ["a0d88ce2cd7e", 16, 126, 100000000, 0, 1])
        base["positive_two_square_fixture"] = check
        assert "witness " in check, check
    out = residual(program)
elif KIND == "projection":
    out = projection(axis)
else:
    raise ValueError(KIND)
with (DEST / "receipt.jsonl").open("w") as stream:
    stream.write(json.dumps(base) + "\n")
    for item in out:
        stream.write(json.dumps(item, separators=(",", ":")) + "\n")
        stream.flush()
        if "witness " in item["stdout"] or any(" 1 1 " in l and l.startswith("positive ") for l in item["stdout"].splitlines()):
            print(json.dumps(item), flush=True)
