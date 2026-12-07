"""Replay the finite component theorem. Requires Python 3 and a C++17 compiler."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import component


ROOT = Path(__file__).resolve().parent
DONOR = ROOT / "donor-5.txt"


def digest(data):
    return sha256(data).hexdigest()


def compile_run(work, source, horizon, args, name):
    exe = work / (source.split(".")[0] + str(horizon))
    if not exe.exists():
        subprocess.run(["g++", "-O3", "-std=c++17", f"-DW845_H={horizon}",
                        str(ROOT/source), "-o", str(exe)], check=True)
    result = subprocess.run([str(exe), str(DONOR), *map(str,args)],
                            capture_output=True, check=True)
    output = result.stdout
    (work/name).write_bytes(output)
    rows = [line.split() for line in output.decode().splitlines()]
    if any(len(row)<4 or row[3] != "closed" for row in rows):
        raise RuntimeError("incomplete search")
    return output


def run(work):
    args = [4,9000000,1,511,1]
    ordinary = "product-convolution.cc"
    logarithmic = "log-derivative.cc"
    one = compile_run(work, ordinary, 137, args, "one-product.txt")
    two = compile_run(work, logarithmic, 137, args, "one-log.txt")
    assert one == two == (ROOT/"single-move-receipt.txt").read_bytes()
    assert len(one.splitlines()) == 126

    a,b = work/"a.txt",work/"b.txt"
    left = compile_run(work,ordinary,125,[*args,0,0,a,0,1,0],"early-product.txt")
    right = compile_run(work,logarithmic,125,[*args,0,0,b],"early-log.txt")
    assert len(left.splitlines()) == len(right.splitlines()) == 126
    sorted_a = sorted(a.read_bytes().splitlines(keepends=True))
    assert sorted_a == sorted(b.read_bytes().splitlines(keepends=True))
    assert len(sorted_a) == 4243
    assert len(set(sorted_a)) == 1613

    third = subprocess.check_output([sys.executable,str(ROOT/"component.py"),str(a)])
    result = json.loads(third)
    assert result == json.loads((ROOT/"component-result.json").read_text())
    fiber = work/"fiber.txt"
    compile_run(work,logarithmic,136,[9,9000000,511,511,1,-125,0,fiber],"fiber-log.txt")
    words = {tuple(l.split()[1:]) for l in fiber.read_text().splitlines()}
    expected = tuple(s[:125//w] for w,s in enumerate(DONOR.read_text().split(),1))
    assert words == set(component.tails(expected))
    assert len(words) == 267
    return dict(component=result, single_move_sha256=digest(one),
                sorted_early_multiset_sha256=digest(b"".join(sorted_a)),
                flat136_sha256=digest(b"".join((" ".join(w)+"\n").encode() for w in sorted(words))),
                donor_sha256=digest(DONOR.read_bytes()))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        print(json.dumps(run(Path(tmp)),sort_keys=True))
