"""Build a reusable path index over digest-checked, immutable upstream PR-head inventories."""
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import tempfile
from urllib.request import Request, urlopen
from zipfile import ZipFile

root = Path(__file__).resolve().parent
out = Path("results")
out.mkdir(exist_ok=True)
manifest = json.loads((root / "source-shards.json").read_text())
db = sqlite3.connect(out / "positive-paths.sqlite")
db.executescript("""
CREATE TABLE head(shard INTEGER, number TEXT, dir TEXT, tree TEXT,
    PRIMARY KEY(shard,number,dir)) WITHOUT ROWID;
CREATE TABLE path(dir TEXT,tree TEXT,name TEXT,blob TEXT,
    PRIMARY KEY(dir,tree,name,blob)) WITHOUT ROWID;
""")
# Inventories use sorted compact JSON. Carry complete entries across buffer boundaries.
rx = re.compile(rb'"(proofs|reductions)/([a-f0-9]{40})":\{|"((?:[^"\\]|\\.){1,900}\.lean)":\["([AMD])","([a-f0-9]{40})"')
insert = "INSERT OR IGNORE INTO path VALUES(?,?,?,?)"
confirmed = 0
reports = []
for item in manifest:
    hash_object = hashlib.sha256()
    url = "https://nightly.link/tharunekam/math-work/actions/artifacts/" + str(item["id"]) + ".zip"
    with tempfile.TemporaryFile() as tmp, urlopen(Request(url, headers={"User-Agent":"open-math historical-source index"}),timeout=150) as response:
        for block in iter(lambda: response.read(1048576), b""):
            hash_object.update(block)
            tmp.write(block)
        assert tmp.tell() == item["bytes"] and hash_object.hexdigest() == item["sha256"], item
        tmp.seek(0)
        with ZipFile(tmp) as archive, archive.open(archive.namelist()[0]) as source:
            first = source.read(250000)
            idx = first.index(b',"relative_trees"')
            header = json.loads(first[:idx] + b"}")
            assert len(header["confirmed"]) == item["confirmed"]
            confirmed += len(header["confirmed"])
            for n, record in header["confirmed"].items():
                for directory, oid in record["dirs"].items():
                    db.execute("INSERT INTO head VALUES(?,?,?,?)",(item["id"],n,directory,oid))
            current = None
            chunk, carry = first[idx:], b""
            pending = []
            while True:
                data = carry + chunk
                stop = max(0,len(data)-1100) if chunk else len(data)
                for match in rx.finditer(data):
                    if match.start() >= stop:
                        break
                    if match[1]:
                        current = (match[1].decode(),match[2].decode())
                    elif match[4] != b"D":
                        assert current is not None
                        name = json.loads(b'"'+match[3]+b'"')
                        pending.append((*current,name,match[5].decode()))
                        if len(pending) >= 2500:
                            db.executemany(insert,pending)
                            pending.clear()
                if not chunk:
                    break
                carry, chunk = data[stop:], source.read(2<<20)
            db.executemany(insert,pending)
    db.commit()
    reports.append({"id":item["id"],"sha256":hash_object.hexdigest(),"confirmed":item["confirmed"]})
    print("scanned",item["id"],"confirmed",confirmed,flush=True)
assert confirmed == 5983
db.executescript("""
CREATE INDEX path_name ON path(name,dir);
CREATE INDEX head_tree ON head(tree,dir);
""")
families = ["Erdos373.erdos_373","mo-403619","oeis-a077766","opg-exact-colorings-of-graphs"]
query = """SELECT p.dir,p.name,p.blob,h.number FROM path p JOIN head h
    ON p.tree=h.tree AND p.dir=h.dir WHERE p.name GLOB ? ORDER BY p.dir,p.name,p.blob,h.number"""
hits = {family:db.execute(query,(family+"*",)).fetchall() for family in families}
(out/"selected-families.json").write_text(json.dumps(hits,separators=(",",":"))+"\n")
stats = {"input_head_records":confirmed,"shards":reports,
         "unique_tree_path_blobs":db.execute("SELECT count(*) FROM path").fetchone()[0],
         "families":{k:len(v) for k,v in hits.items()}}
(out/"index-receipt.json").write_text(json.dumps(stats,indent=2)+"\n")
db.commit()
db.close()
print(json.dumps(stats["families"]),flush=True)
