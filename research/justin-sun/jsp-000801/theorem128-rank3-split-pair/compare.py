import collections, hashlib, pathlib
a=pathlib.Path("producer.tsv").read_bytes()
b=pathlib.Path("verifier.tsv").read_bytes()
assert a==b, "independent inventory and graph result mismatch"
rows=a.decode().splitlines()
counts=collections.Counter("degenerate" if "degenerate" in x else "covered" if "covered" in x else "survivor" if "hit=1" in x else "excluded" for x in rows)
print("patterns",len(rows),"counts",dict(counts))
print("sha256",hashlib.sha256(a).hexdigest())
for x in rows:
    if "hit=1" in x: print("SURVIVOR",x)
