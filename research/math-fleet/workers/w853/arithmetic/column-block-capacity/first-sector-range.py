"""Archive and check consecutive full first-distance sectors, including split sectors."""
import argparse
import hashlib
import importlib
import json
from math import factorial
from pathlib import Path
import tarfile
import tempfile

sector = importlib.import_module("hybrid-sector-archive")

def collect(n, first, last, folder, replay):
    assert 1 <= first <= last < n
    files = {}
    summaries = []
    for i in range(first, last + 1):
        summary, block = sector.verify(folder, i, replay)
        assert summary["order"] == n and not files.keys() & block.keys()
        files.update(block)
        summaries.append(summary)
    covered = (last-first+1)*factorial(n-2)
    identity = int(first == 1)
    assert sum(int(s["strict"]) for s in summaries) == covered-identity
    assert sum(int(s["identity"]) for s in summaries) == identity
    return {"order":n, "first":first, "last":last, "covered":str(covered),
            "strict":str(covered-identity), "identity":str(identity), "sectors":summaries,
            "original_root_verdict":None}, files

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_subparsers(dest="action",required=True)
    pack=group.add_parser("pack")
    pack.add_argument("n",type=int); pack.add_argument("first",type=int);pack.add_argument("last",type=int)
    pack.add_argument("source",type=Path);pack.add_argument("manifest",type=Path)
    check=group.add_parser("check")
    check.add_argument("manifest",type=Path);check.add_argument("--replay",action="store_true")
    opt=parser.parse_args(); archive=opt.manifest.with_suffix(".tar.gz")
    if opt.action=="pack":
        row,files=collect(opt.n,opt.first,opt.last,opt.source,False)
        archive.write_bytes(sector.archive_files(files))
        row["archive_sha256"]=hashlib.sha256(archive.read_bytes()).hexdigest()
        opt.manifest.write_text(json.dumps(row,indent=2)+"\n")
    else:
        row=json.loads(opt.manifest.read_bytes())
        assert row.pop("archive_sha256")==hashlib.sha256(archive.read_bytes()).hexdigest()
        with tempfile.TemporaryDirectory() as td, tarfile.open(archive) as bundle:
            members=bundle.getmembers()
            assert all(m.isfile() and Path(m.name).name==m.name for m in members)
            assert len({m.name for m in members})==len(members)
            bundle.extractall(td,filter="data")
            actual, files=collect(row["order"],row["first"],row["last"],Path(td),opt.replay)
            assert row==actual and set(files)=={m.name for m in members}
    print(json.dumps({k:row[k] for k in ("order","first","last","covered","strict","identity")}))
if __name__=="__main__":main()
