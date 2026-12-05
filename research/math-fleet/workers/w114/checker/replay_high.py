"""Reconstruct W43's frozen High subtree and validate its complete preorder structure."""
from collections import Counter
import gzip
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile

def varint(n):
    assert n >= 0
    out = bytearray()
    while n >= 128:
        out.append((n & 127) | 128)
        n >>= 7
    out.append(n)
    return out

def getvar(stream):
    value = shift = 0
    while True:
        raw = stream.read(1)
        if not raw: raise ValueError("truncated ULEB128 integer")
        b = raw[0]
        value |= (b & 127) << shift
        if b < 128:
            return value
        shift += 7

def main():
    checkout, provenance, output = map(Path, sys.argv[1:])
    source = json.loads(provenance.read_bytes())
    root = source["original_subtree"]["start"]
    end = source["original_subtree"]["end_exclusive"]
    n = end - root
    assert n == source["original_subtree"]["states"]
    manifest_path = checkout / source["original_manifest"]["path"]
    original_manifest = json.loads(manifest_path.read_bytes())
    sums = {Path(d["archive"]).name:d["sha256"] for d in original_manifest["sources"]}
    parent, incoming, count, height, packed_size, degrees, upper_delta, gap = ([None]*n for _ in range(8))
    archives = []
    root_children = None
    for part in source["delta_archives"]:
        path = checkout / part["path"]
        raw = path.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        oid = hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
        assert len(raw)==part["size"] and oid==part["sha"] and sums[path.name]==sha
        rows = 0
        with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as archive:
            for member in archive:
                if not member.isfile() or "/sealed" not in member.name or not member.name.endswith(".jsonl"):
                    continue
                for line in archive.extractfile(member):
                    r = json.loads(line)
                    idx = r["id"]
                    if not root <= idx < end: continue
                    i = idx-root
                    assert parent[i] is None
                    p = r["incoming_prime"]
                    assert r["parent"]<idx and r["N"]==p+1 and r["V"]==16*r["U"]
                    if idx==root:
                        assert r["parent"]==source["original_parent"]
                        root_children=[prime for prime, _ in r["children"]]
                    else: assert root<=r["parent"]
                    delta = r["U"]-r["N"]
                    assert delta>=0 and 0<=r["cutoff_mantissa"]<256 and delta==r["cutoff_mantissa"]<<r["cutoff_exponent"]
                    parent[i], incoming[i], upper_delta[i] = r["parent"], p, delta
                    degree=len(r["children"])
                    degrees[i]=degree
                    size = len(varint(degree+1))+len(varint(delta))
                    next_id = idx+1
                    depth = 1
                    previous = r["N"]-1
                    for prime,child in r["children"]:
                        j=child-root
                        assert idx<child<end and child==next_id
                        assert parent[j]==idx and incoming[j]==prime and previous<prime<r["U"]
                        edge=prime-previous-1
                        assert gap[j] is None
                        gap[j]=edge
                        size+=len(varint(edge))+packed_size[j]
                        depth=max(depth,1+height[j])
                        next_id+=count[j]
                        previous=prime
                    assert (next_id-idx,depth,size)==(r["subtree_nodes"],r["height"],r["packed_bytes"])
                    count[i], height[i], packed_size[i] = next_id-idx,depth,size
                    rows+=1
        archives.append({"path":part["path"],"git_blob":oid,"sha256":sha,"rows_in_subtree":rows})
    assert sum(x["rows_in_subtree"] for x in archives)==n
    assert root_children==source["original_subtree"]["first_child_primes"]
    assert (count[0],height[0],packed_size[0])==(n,source["original_subtree"]["height"],source["original_subtree"]["encoded_bytes"])
    payload=bytearray()
    stack=[]
    for i in range(n):
        idx=root+i
        while stack and idx>=stack[-1]+count[stack[-1]-root]:stack.pop()
        assert parent[i]==(stack[-1] if stack else source["original_parent"])
        stack.append(idx)
        if i:payload.extend(varint(gap[i]))
        payload.extend(varint(degrees[i]+1))
        payload.extend(varint(upper_delta[i]))
    assert len(payload)==packed_size[0]
    reader=io.BytesIO(payload)
    for i in range(n):
        if i:assert getvar(reader)==gap[i]
        assert getvar(reader)==degrees[i]+1 and getvar(reader)==upper_delta[i]
    assert not reader.read(1)
    output.mkdir(parents=True,exist_ok=True)
    compressed=gzip.compress(payload,compresslevel=9,mtime=0)
    assert gzip.decompress(compressed)==payload
    (output/"high-subtree.uleb128.gz").write_bytes(compressed)
    result={"scope":"W43 archived numerical High subtree structure and lossless cutoff/edge replay",
            "canonical_witness_certified":False,"worker":"w114","source_commit":source["original_source_commit"],
            "root":root,"parent":source["original_parent"],"end_exclusive":end,"states":n,"height":height[0],
            "first_child_primes":root_children,"packed_bytes":len(payload),"packed_sha256":hashlib.sha256(payload).hexdigest(),
            "compressed_bytes":len(compressed),"compressed_sha256":hashlib.sha256(compressed).hexdigest(),
            "degree_counts":dict(sorted(Counter(degrees).items())),"max_cutoff_delta_bits":max(x.bit_length() for x in upper_delta),
            "archives":archives,"exit":0}
    (output/"receipt.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ["archives","degree_counts"]}))

if __name__=="__main__":
    main()
