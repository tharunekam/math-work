"""Feed the immutable reference catalogue and certificate patterns to the orbit checker."""
import argparse
import gzip
from hashlib import file_digest, sha1
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

def main():
    p = argparse.ArgumentParser()
    p.add_argument("n", type=int, choices=(5, 6, 7))
    p.add_argument("source", type=Path)
    p.add_argument("certificates", type=Path)
    p.add_argument("binary", type=Path)
    args = p.parse_args()
    dependencies = runpy.run_path(str(Path(__file__).with_name("check-lower-generation.py")))
    for name, pin in dependencies["PINS"].items():
        data = (args.source/name).read_bytes()
        assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == pin, name
    filename, pin = dependencies["ASSETS"][args.n]
    asset = args.certificates / filename
    with asset.open("rb") as stream:
        assert file_digest(stream, "sha256").hexdigest() == pin
    sys.path.insert(0, str((args.source/"certificates").resolve()))
    import generate as g

    binary = args.binary.resolve()
    proc = subprocess.Popen([binary,str(args.n)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    pattern = re.compile(r'"n":(\d+),"pattern":\[([0-9,]*)\]')
    def emit(role,n,word):
        proc.stdin.write(f"{role} {n} {''.join(map(str,word))}\n")
    for s in range(4,args.n):
        for w in g.kept(s):
            emit("T",s,w)
    for w in g.kept(args.n):
        emit("K",args.n,w)
    records = 0
    opener = gzip.open if filename.endswith(".gz") else open
    with opener(asset, "rt") as stream:
        for line in stream:
            match = pattern.search(line[:300])
            assert match, line[:100]
            if int(match[1]) == args.n:
                emit("C",args.n,match[2].split(","))
                records += 1
    proc.stdin.close()
    report = json.loads(proc.stdout.read())
    assert proc.wait() == 0
    total, kept, excluded = dependencies["EXPECTED"][args.n]
    assert (report["orbits"],report["kept"],report["excluded"]) == (total,kept,excluded)
    assert excluded == records
    print(json.dumps(report, separators=(",",":")),flush=True)

if __name__ == "__main__":
    main()
