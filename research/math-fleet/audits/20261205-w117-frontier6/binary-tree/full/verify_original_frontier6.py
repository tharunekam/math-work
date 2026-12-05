"""Check the original historical frontier-6 certificate under exactly its 23 signed units."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time


FORMULA_SHA256 = "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
FRONTIER_SHA256 = "71c1d494f7539da69a048e858f690864600738fdcdd4c227983259176f9f5ac0"
TREE_SHA256 = "5c4aba51c691a39350de2dd7054ee2f69e61af424aebbfd92caf8ae70cc0c344"
CHECKER_SHA256 = "060f7a9261e09828764f53b7fb061bed1206f3c642a3b0ecb27e7388b4580d33"
OPERATIONS = 8_400_253


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("formula",type=Path)
    p.add_argument("historical",type=Path)
    p.add_argument("tree",type=Path)
    p.add_argument("--source",type=Path,default=Path(__file__).with_name("checked_tree.cpp"))
    p.add_argument("--compiler",default="g++")
    a = p.parse_args()
    for path, expected in [(a.formula,FORMULA_SHA256),(a.historical,FRONTIER_SHA256),
                           (a.tree,TREE_SHA256),(a.source,CHECKER_SHA256)]:
        if digest(path)!=expected:raise ValueError(f"unexpected digest for {path}")
    entry=json.loads(a.historical.read_bytes())["frontier"][6]
    guard=entry["cube"]
    assert entry["index"]==6 and len(guard)==23 and len(set(map(abs,guard)))==23
    with tempfile.TemporaryDirectory() as folder:
        directory=Path(folder)
        raw=directory/"frontier6.u16le"
        with gzip.open(a.tree,"rb") as src, raw.open("wb") as dst:
            while chunk:=src.read(1048576):dst.write(chunk)
        assert raw.stat().st_size==2*OPERATIONS
        exe=directory/"original-tree-check"
        compile_cmd=[a.compiler,"-std=c++20","-O1","-Wall","-Wextra","-o",str(exe),str(a.source)]
        compiled=subprocess.run(compile_cmd,capture_output=True,text=True)
        if compiled.returncode:raise RuntimeError(compiled.stderr)
        cmd=[str(exe),str(a.formula),str(raw),*map(str,guard)]
        start=time.monotonic()
        checked=subprocess.run(cmd,capture_output=True,text=True)
        if checked.returncode:raise RuntimeError(checked.stderr)
        r=json.loads(checked.stdout)
        assert r["verified"] and r["operations"]==OPERATIONS
        assert r["unit_conflicts"]==r["binary_resolutions"]+1
        assert r["unit_conflicts"]+r["binary_resolutions"]==OPERATIONS
        print(json.dumps(dict(r,frontier_index=6,original_guard=guard,
                              formula_sha256=FORMULA_SHA256,historical_sha256=FRONTIER_SHA256,
                              certificate_sha256=TREE_SHA256,verifier_source_sha256=CHECKER_SHA256,
                              compiler_binary_sha256=digest(exe),compiler_stdout=compiled.stdout,
                              compiler_stderr=compiled.stderr,seconds=round(time.monotonic()-start,4),
                              command=["original-tree-check",str(a.formula),"<decompressed tree>",*map(str,guard)]),
                         indent=2))


if __name__=="__main__":
    main()
