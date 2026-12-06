"""Replay the all-orientations one-weight bound and the exact 85-arc census."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
MODELS=HERE.parent.parent/"uniform-sixteen"/"markstrom-335.gz"
COMMON=HERE.parent/"ordinary336-exclusion"/"source.cjs"

def execute(argv, source=None, output=None):
    with (open(source,"rb") if source else open("/dev/null","rb")) as stream:
        result=subprocess.run(argv,stdin=stream,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    if output:
        Path(output).write_bytes(result.stdout)
    return result.stdout.decode(),result.stderr.decode()

def sha(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()

def main():
    expected=json.loads((HERE/"receipt.json").read_text())
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        data=gzip.decompress(MODELS.read_bytes())
        assert len(data)==958*70
        source=root/"ordinary335.txt"
        words=["".join(str(data[i+j//8]>>(j&7)&1) for j in range(560)) for i in range(0,len(data),70)]
        assert all(w.count("1")==335 for w in words)
        source.write_text("".join(w+"\n" for w in words))
        binary=root/"check"
        execute(["c++","-O3","-std=c++20","-Wall","-Wextra","-Werror",HERE/"one_weight.cpp","-o",binary])
        cert=root/"cubics.txt"
        rows=root/"rows.txt"
        _,summary=execute([binary,"16",cert],source,rows)
        assert summary.strip()==expected["orientation_search"]
        bernstein,_=execute([sys.executable,HERE/"bernstein.py",cert])
        assert json.loads(bernstein)==expected["independent_polynomial_check"]
        witness=root/"arc-witnesses.jsonl"
        arc,_=execute(["node",HERE/"arc_witness.cjs",COMMON,source,witness])
        assert json.loads(arc)==expected["independent_arc_maximum"]
        for p in (cert,rows,witness):
            assert sha(p)==expected["sha256"][p.name]
        print(summary.strip())
        print(bernstein.strip())
        print(arc.strip())

if __name__=="__main__":
    main()
