import argparse
import hashlib
from pathlib import Path
import sqlite3
import zipfile
from inspect_reductions import expected_objects

parser=argparse.ArgumentParser()
parser.add_argument("archive",type=Path);parser.add_argument("output",type=Path)
opt=parser.parse_args()
raw=opt.archive.read_bytes()
if hashlib.sha256(raw).hexdigest()!="88823c40ca1b5857898f904606284aa0ac4fa56ca437c9fd8c0f2ed491391193":
    raise ValueError("Source artifact digest differs")
with zipfile.ZipFile(opt.archive) as z:
    db=sqlite3.connect(":memory:")
    db.deserialize(z.read("cache.sqlite"))
with db:
    if db.execute("PRAGMA quick_check").fetchall()!=[("ok",)]:raise ValueError("Invalid tree database")
    rows=[r[0] for r in db.execute("SELECT oid FROM trees WHERE kind='reductions' ORDER BY oid")]
opt.output.write_text("\n".join(rows)+"\n")
print(f"Verified {len(expected_objects(opt.output))} source trees")
