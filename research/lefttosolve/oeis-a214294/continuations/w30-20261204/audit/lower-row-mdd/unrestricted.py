"""Replay both unrestricted upper repertoires against the exact lower geometry."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zlib


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main(five, six, output):
    here = Path(__file__).resolve().parent
    output.mkdir(parents=True, exist_ok=False)
    m5 = json.loads(five.read_bytes())
    assert digest(five.read_bytes()) == "8b643451290b3cf3392174f846f8aa647371322f5dc92d39b51cac45901aac30"
    masks = [m for p in m5 for m in p["masks"]]
    assert len(m5) == 12 and len(set(masks)) == len(masks) == 598
    check = subprocess.run([sys.executable, "-I", str(here / "normalized.py"), "9"],
        input="\n".join(masks), text=True, capture_output=True, check=True)
    print(check.stdout)
    (output / "five.log").write_text(check.stdout)
    assert "'join': 42" in check.stdout and "'first': 467" in check.stdout
    raw = six.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == "540ee3e623efc37503fc6ac08aa28662b31ac6ff"
    data = json.loads(zlib.decompress(raw))
    extra = {m for p in data["two_spine"] for m in p["masks"]}
    cases = [extra, set.union(extra, *(set(data[f]["physical"]) for f in ("23", "24", "33")))]
    subprocess.run(["g++", "-std=c++20", "-O3", str(here.parent / "direct-lower" / "lower.cpp"),
                    "-o", str(output / "lower")], check=True)
    for name, s, n, inp, out in zip(("two_spine", "all"), cases, (316, 68770),
            ("1a882d4b25df69129df0554081ed202f5acda6badb775d26d6a09699c6d0ca69", "3f7578e071ca93483c2b2e00db78f81a0096de5662c430202324da9a5d01c8ee"),
            ("49251b9c23c01fd2a1d638a649864e46e7f4fd7a8317202bf78edf1ea9a00507", "51cbf3e00c3838c7a51936765b0817fd4c3126d16ef8ef2d074cd92d75628540")):
        masks = sorted(s)
        assert len(masks) == n and digest(("\n".join(masks) + "\n").encode()) == inp
        words = ["".join(str(((v >> j) & 1) + 2 * ((v >> (33 + j)) & 1))
                         for j in range(33)) for v in map(lambda x: int(x, 16), masks)]
        run = subprocess.run([str(output / "lower"), "--eight"],
            input=str(n) + "\n" + "\n".join(words) + "\n", text=True, capture_output=True, check=True)
        assert digest(run.stdout.encode()) == out
        (output / (name + ".tsv")).write_text(run.stdout)
        rows = [line.split() for line in run.stdout.splitlines()]
        assert len(rows) == n and all(int(x[-1]) == 0 for x in rows)
        print(name, n, inp, out, run.stderr.strip(), dict(collections.Counter(x[1] for x in rows)))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    for arg in ["five", "six", "output"]:
        cli.add_argument(arg, type=Path)
    args = cli.parse_args()
    main(args.five.resolve(), args.six.resolve(), args.output.resolve())
