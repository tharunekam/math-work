"""Re-encode all 2,060 inner cut states using only the product of their factors for c and D."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
source = args.source.read_text()
factors = list(map(int, re.findall(r"private def factors : Array ℕ := #\[([\d,]+)\]", source)[-1].split(",")))
needle = """  let (c,j) := readNat j
  let (e,j) := readNat j
  let (len,j) := readNat j
  let (ids,j) := numbers len j
  let xs := ids.map fun k => (factors[k]?).getD 0"""
replacement = """  let (len,j) := readNat j
  let (ids,j) := numbers len j
  let xs := ids.map fun k => (factors[k]?).getD 0
  let support := 6*xs.prod
  let d := 2^((33*support/32).log2)
  let zero := decide (15*support ≤ 16*d)
  let c := if zero then 0 else 1
  let D := if zero then d else 2^((99*support/32).log2)"""
root = "⟨⟨l,xs.foldl max 0,c,2^e,xs⟩"
assert source.count(needle) == source.count(root) == 1
new = source.replace(needle, replacement).replace(root, "⟨⟨l,xs.foldl max 0,c,D,xs⟩")
def read(n):
    value = shift = 0
    while shift < 224:
        n, byte = divmod(n,256)
        value += (byte & 127) << shift
        if byte < 128:
            return value,n
        shift += 7
    raise ValueError("Unterminated code")
def states(rhs):
    n=int(rhs,16)
    l,n=read(n)
    c,n=read(n)
    e,n=read(n)
    shortened=l+256*n
    length,n=read(n)
    ids=[]
    for _ in range(length):
        i,n=read(n)
        ids.append(i)
    return shortened,l,c,e,[factors[i] for i in ids],n
seen=set()
rows=[]
def rewrite(m):
    name,ctor,old=m.groups()
    compressed,l,c,e,xs,end=states(old)
    product=math.prod(xs)
    assert product not in seen
    seen.add(product)
    n=6*product
    candidates=[]
    for threes in range(3):
        twice_k=(3**threes)*n
        a=(33*twice_k//32).bit_length()-1
        if 15*twice_k<=16*(1<<a):
            candidates.append((threes,a))
    assert candidates==[(c,e)] and c in (0,1)
    assert 15*6*3**c*product<=16*(1<<e)
    assert 32*(1<<e)<=33*6*3**c*product
    # Independent round trip from the newly encoded cut, including untouched cursor words.
    n=compressed
    lev,n=read(n)
    size,n=read(n)
    values=[]
    for _ in range(size):
        idx,n=read(n)
        values.append(factors[idx])
    assert (lev,values,n)==(l,xs,end)
    rows.append([name,ctor,c,e,str(product),hex(end)])
    return f"def {name} := {ctor} {hex(compressed)}"
new,n=re.subn(r"(?m)^def (a\d+) := ([CM]) (0x[0-9a-f]+)(?= )",rewrite,new)
assert n==len(seen)==2060
def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
data=new.encode()
args.output.write_bytes(data)
receipt={"source_blob":blob(source.encode()),"result_blob":blob(data),"sha256":hashlib.sha256(data).hexdigest(),
         "source_bytes":len(source.encode()),"result_bytes":len(data),"saved_bytes":len(source.encode())-len(data),
         "exact_decoded_states":n,"distinct_prime_products":len(seen),"one_three_states":sum(x[2] for x in rows),
         "min_dyadic_exponent":min(x[3] for x in rows),"max_dyadic_exponent":max(x[3] for x in rows),
         "decoded_product_and_cursor_sha256":hashlib.sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest(),
         "verification":"Compared all original and proposed typed-state fields, the order of every factor, and the complete accumulator carrying the prior plus both cursor boundaries. All 2060 supports admitted exactly the original c and exponent among c=0,1,2; all are from the 47 branch with c≤1. This is numerical and static; a new file needs its own stock checker."}
args.output.with_suffix(".json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt))
