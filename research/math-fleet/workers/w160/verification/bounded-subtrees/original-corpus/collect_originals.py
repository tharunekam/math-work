"""Recover all 882 original Lean digest rows from twelve authenticated Actions ZIPs."""
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import zipfile


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()


def require(ok, name):
    if not ok:
        raise ValueError(name)


def read(name, oid):
    raw = (Path(__file__).resolve().parent/name).read_bytes()
    require(git(raw) == oid, name)
    return json.loads(raw)


def main():
    corpus = read("origins.json", "ad3041af8eeffd1073d235a7ab67f1f25bf10ac7")
    archives = read("artifacts.json", "939e368ad0913fec00cb3b79af427f0c99893482")
    rows = {row["id"]: row["source"] for row in corpus["rows"]}
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    records = {}
    for a in archives["original_direct_shards"]:
        path = out/(str(a["id"])+".zip")
        raw = path.read_bytes() if path.exists() else subprocess.check_output(
            ["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{a['id']}/zip"], timeout=90)
        require(len(raw) == a["bytes"] and sha(raw) == a["sha256"], str(path))
        if not path.exists():
            path.write_bytes(raw)
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            require(len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None, str(path))
            checked, cat = [json.loads(z.read(k)) for k in ("check.json","catalogue.json")]
            require(checked["worker_commit"] == cat["worker_commit"] == a["source"], str(path))
            require(corpus["compiler"] in checked["lean"] and "version 4.33.1" in checked["lean"], str(path))
            require(cat["shard"] == a["shard"] and set(map(int,cat["roots"])) == set(a["ids"]), str(path))
            for n in a["ids"]:
                name, target = f"Root{n}", f"W160TenRoot{n}.sparse_root"
                item, src = checked["modules"][name], z.read(f"sources/{name}.lean")
                require(len(src) == rows[n]["bytes"] and git(src) == rows[n]["git"], name)
                require(sha(src) == rows[n]["sha256"] == item["source_sha256"] == cat["roots"][str(n)]["source_sha256"], name)
                require(sha(src+f"\n#print axioms {target}\n".encode()) == item["checker_input_sha256"], name)
                obj = item["object_sha256"]
                require(len(obj) == 64 and all(c in "0123456789abcdef" for c in obj), name)
                require(item["exit"] == 0 and set(item["axioms"]) == {target} and
                        set(item["axioms"][target]) <= {"propext","Classical.choice","Quot.sound"},name)
                require(n not in records and target.encode() in z.read(name+".log"), name)
                records[n] = {"zip":a["id"], "source":sha(src), "checker":item["checker_input_sha256"],
                              "object":obj, "axioms":item["axioms"][target]}
        print("Authenticated", a["id"], "and", len(a["ids"]), "original rows", flush=True)
    require(len(records) == 882,"coverage")
    b = (json.dumps(records,sort_keys=True,separators=(",",":"))+"\n").encode()
    (out/"original-882-records.json").write_bytes(b)
    print("BEGIN W160 ORIGINAL 882",len(b),sha(b),flush=True)
    print(base64.b64encode(gzip.compress(b,mtime=0)).decode(),flush=True)
    print("END W160 ORIGINAL 882",flush=True)


if __name__ == "__main__":
    main()
