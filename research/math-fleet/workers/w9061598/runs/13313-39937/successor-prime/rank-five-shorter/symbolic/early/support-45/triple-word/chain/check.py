"""Check the terminal affine divisor constraint on the first 47 long strict chains."""
import collections
import hashlib
import json
import math
import pathlib
import subprocess
import sys

exe = pathlib.Path(sys.argv[1]).resolve()
src = pathlib.Path(sys.argv[2]).resolve()
out = pathlib.Path(sys.argv[3]).resolve()
indices = [int(i) for i in sys.argv[4:]]
out.mkdir(parents=True, exist_ok=True)
rows = json.loads((src/"fixed-companions.json").read_text())["rows"]
counter = collections.Counter()
for r in rows:
    assert r["kind"] == "descendant" and r["tag"] == "from-Q"
    j, m, w = map(int,(r["j"],r["m"],r["w"]))
    J, B = j*m*w, w*(m+1)+1
    counter[J, B] += 1
    assert int(r["firstK"]) > 12734989917602
    assert int(r["lastK"]) <= 108936872768829
    low = J*(13313+39936*int(r["firstK"]))-B
    high = J*(13313+39936*int(r["lastK"]))-B
    for x in (low, high):
        assert (x-1) % 16 != 0
    assert ((low-1) & (1-low)) == ((high-1) & (1-high))
families = [tuple(map(int,l.split())) for l in (src/"families.txt").read_text().splitlines()]
assert len(rows) == 47 and len(counter) == len(families) == 28
assert {(j,d):n for j,d,n in families} == counter
seeds = [tuple(map(int,l.split())) for l in (src/"seeds.txt").read_text().splitlines()]
assert len(seeds) == 20 and len(set(d for d,s in seeds)) == 20
C = (2**3328+1)//((2**256+1)*13313*39937)
factors = [C*J**a+B**a for J,B,_ in families for a in range(1,60,2)]
while len(factors) > 1:
    factors = [factors[i]*factors[i+1] if i+1 < len(factors) else factors[i] for i in range(0,len(factors),2)]
bits = factors[0].bit_length()
expected = []
for i in indices:
    records = []
    for method in ("scalar","quadratic"):
        dest = out/f"character-{i:02d}-{method}.json"
        cmd = [str(exe),str(src/"families.txt"),str(src/"seeds.txt"),"0","28",str(i),method,"three-level",str(dest)]
        subprocess.run(cmd,check=True)
        record = json.loads(dest.read_text())
        assert (record["bits"], record["d"], record["intervals"],record["gcd"],record["i"]) == (bits, seeds[i][0],47,"1",i)
        assert math.gcd(C,int(record["result"])-2)==1
        records.append(record["result"])
    assert records[0] == records[1]
    expected.append([i,seeds[i][0],hashlib.sha256(records[0].encode()).hexdigest()])
    print("Verified",i,seeds[i][0],bits,flush=True)
(out/"complete.json").write_text(json.dumps({"forms":28,"intervals":47,"exponentBits":bits,"characters":expected},indent=2)+"\n")
