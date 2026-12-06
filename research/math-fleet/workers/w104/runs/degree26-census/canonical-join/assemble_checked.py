"""Fail-closed artifact assembly for the exact degree26 join.

Usage: python assemble_checked.py MANIFEST.json EMPTY_OBJECT_DIR
The manifest must be assembled from the successful Actions jobs and trusted
artifact metadata. Do not use the smoke chart or any partial ambient batch.
Keys: ambient (list of 16 records, each with batch, file, sha256), chart
(file, sha256), interface (file, sha256). File paths relative to manifest.
This checks bytes, imported object consistency and previous axiom receipts;
the actual final theorem still requires a new Lean compilation/reimport.
"""
from pathlib import Path
import ast, hashlib, json, re, sys, zipfile

manifest, out = map(Path, sys.argv[1:])
cfg = json.loads(manifest.read_bytes())
assert not out.exists() or not any(out.iterdir()), "use an empty output directory"
out.mkdir(parents=True, exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()
allowed = {"propext", "Classical.choice", "Quot.sound"}
packed_digest = "ae2ae9f3b7223d04ab429f54f686d891a699f9e20ff08a1a4bf8f122a3591d1f"
statement_digest = "dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737"
foundation_digest = "a4e5f3a784144613b3dcf2b06e6246fc4ff70b60e16f6ecf0c5893eadd5f195b"
window_digest = "2bd9f5e712d55f70edfc517fa4c159ce3499554c3ea483a8462468d8642c1458"

def archive(rec):
    p = manifest.parent / rec["file"]
    assert sha(p.read_bytes()) == rec["sha256"], p
    z = zipfile.ZipFile(p)
    assert len(z.namelist()) == len(set(z.namelist())), p
    assert z.testzip() is None, p
    assert b"4.33.1" in z.read("lean-version.txt"), p
    return z

def put(name, data):
    p = Path(name)
    assert not p.is_absolute() and ".." not in p.parts, p
    assert p.suffix in {".lean", ".olean"}, p
    p = out / p
    if p.exists():
        assert p.read_bytes() == data, ("inconsistent import; rebuild exact closure", p)
    else:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)

def axiom(log, name):
    assert "sorryAx" not in log and "error:" not in log and "warning:" not in log
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
    if m:
        assert {a.strip() for a in m[1].split(",") if a.strip()} <= allowed, name
    else:
        assert "'" + name + "' does not depend on any axioms" in log, name

def objects(z):
    hashes = {}
    for line in z.read("objects.sha256").decode().splitlines():
        h, name = line.split("  ", 1)
        assert name.startswith("objects/") and name not in hashes
        b = z.read(name)
        assert sha(b) == h, name
        hashes[name] = h
        rel = name.removeprefix("objects/")
        if rel not in ("Reimport.lean", "Reimport.olean"):
            put(rel, b)
    return hashes

# Ambient archives: authenticate all exact input rows and reconstruct their
# original packed serialization instead of trusting a row count.
ambient = sorted(cfg["ambient"], key=lambda r:r["batch"])
assert [r["batch"] for r in ambient] == list(range(16))
keys, packed = [], []
for rec in ambient:
    b = rec["batch"]
    with archive(rec) as z:
        hashes = objects(z)
        assert hashes["objects/OMAStatements/S_oeis_a401119.lean"] == statement_digest
        assert hashes["objects/Degree26Foundation.lean"] == foundation_digest
        assert hashes["objects/Degree26Window.lean"] == window_digest
        assert z.read("inputs.sha256").decode().splitlines() == [
            "7444cf1137ba7b683f72fe3c56070b39e07497179a02fc23cc969d17843e6131  all.tsv",
            packed_digest + "  packed.tsv"]
        module = f"Degree26Batch{b:02d}"
        src = z.read("objects/" + module + ".lean").decode()
        log = z.read("reimport.log").decode()
        ids = range(39*b, min(39*(b+1),619))
        for g in ids:
            axiom(log, f"MathFleet.W104.Degree26.negative{g:03d}_sound")
            m = re.search(rf"def negative{g:03d} : [^\n]+ :=\n\s*(\[.*?\])\ntheorem negative{g:03d}_checked", src, re.S)
            assert m, g
            vals = ast.literal_eval(m[1])
            assert len(vals) == (64 if g<618 else 21)
            for d,y,ps in vals:
                assert len(ps)==3 and all(len(p)==3 for p in ps)
                keys.append(d)
                packed.append("\t".join(map(str,(d,y,*[j for p in ps for j in p])))+"\n")
assert len(keys)==39573 and keys==sorted(set(keys))
assert sha("".join(packed).encode())==packed_digest

# Full chart: every source and compiled object must match its per-module
# verdict; the decoded key blocks must match the physical witness order.
with archive(cfg["chart"]) as z:
    v = json.loads(z.read("verdict.json"))
    assert v["accepted"] is True and v["rows"]==237597
    assert v["head"]=="d2c3421e4f634e234cb1436437b2cc16001dca17"
    assert len(v["modules"])==554
    for m, rec in v["modules"].items():
        assert re.fullmatch(r"[A-Za-z0-9_]+",m), m
        for ext in ("lean","olean"):
            name=m+"."+ext
            b=z.read("objects/"+name)
            assert sha(b)==rec["source_sha256" if ext=="lean" else "olean_sha256"]
            put(name,b)
    assert "Degree26Chart" in v["modules"]
    axiom(z.read("reimport.log").decode(),"MathFleet.W104.Degree26Chart.all_seeds")
    src=z.read("objects/Degree26ChartData.lean").decode()
    m=re.search(r"def keyBlocks : Array Nat := #(\[[^\n]+\])",src)
    assert m
    blocks=ast.literal_eval(m[1])
    assert len(blocks)==619
    assert all(b>=0 and b.bit_length()<=26*(64 if i<618 else 21) for i,b in enumerate(blocks))
    assert [(blocks[i//64]>>(26*(i%64)))%67108864 for i in range(39573)]==keys

# Conditional interface archive carries the verified W23 original import
# closure, ground-13 modules and exact normalization. No duplicate differing
# object is silently chosen: a mismatch aborts for an exact-source rebuild.
with archive(cfg["interface"]) as z:
    hashes=objects(z)
    assert hashes["objects/OMAStatements/S_oeis_a401119.lean"]==statement_digest
    for m in ("Degree26NormalizationArithmetic","Degree26Normalization","Degree26UpperCore",
              "BaseThirteen","Degree26ChartData"):
        for ext in ("lean","olean"):
            assert "objects/"+m+"."+ext in hashes
    log=z.read("reimport.log").decode()
    axiom(log,"MathFleet.W104.Degree26Normalization.normalize_slot")
    axiom(log,"MathFleet.W104.Degree26UpperCore.exact_of_checked_interfaces")

print("All 619 ambient groups, 39573 rows, 554 chart modules and normalization/interface objects authenticated.")
print("Generate index.py into this directory, compile exact index and final candidate, then fresh reimport.")
