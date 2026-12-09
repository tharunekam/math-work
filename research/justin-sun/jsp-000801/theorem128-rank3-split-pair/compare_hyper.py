import hashlib, pathlib, re
a=pathlib.Path("hyper.tsv").read_text().splitlines()
b=pathlib.Path("hyperverify.tsv").read_text().splitlines()
assert len(a)==len(b)==17
assert all("hit=" in x for x in a+b)
assert [re.sub(r" nodes=\d+","",x) for x in a]==[re.sub(r" nodes=\d+","",x) for x in b]
print("hypergraph patterns",len(a),"survivors",sum("hit=1" in x for x in a))
for field in ["edges","triples","forbidden"]:
    print(field,sum(int(re.search(field+r"=(\d+)",x)[1]) for x in a))
for f in ["hyper.tsv","hyperverify.tsv"]:
    print(f,hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest())
for x in a: print(x)
