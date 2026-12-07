"""Measure exact reuse and ULEB128 sizes across every already verified population-22 tree."""
from collections import Counter
from functools import reduce
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2]
MANIFEST = WORKER/"checker/restored-full22-originals.json"
CATALOGUE = WORKER/"census/population22.u64le"

def leb(value):
    assert value >= 0
    result = bytearray()
    while value >= 128:
        result.append(value % 128 + 128)
        value //= 128
    result.append(value)
    return bytes(result)

def frame(values):
    return b"".join(map(leb,values))

def intern(table,key):
    if key not in table:
        table[key] = len(table)
    return table[key]

def main():
    raw = CATALOGUE.read_bytes()
    assert sha256(raw).hexdigest() == "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"
    words = [word for word, in struct.iter_unpack("<Q",raw)]
    leaves,branches,units,fractions,pairs = {},{},{},{},{}
    use = Counter()
    metrics = Counter()
    roots = []
    def visit(node):
        if node[0] == "s":
            metrics["branches"] += 1
            first, second = visit(node[2]),visit(node[3])
            return 2*intern(branches,frame([node[1],first,second]))+1
        assert node[0] in ("l","r")
        metrics["leaves"] += 1
        den = node[1]
        original = [(i,1) for i in node[2]] if node[0] == "l" else node[2]
        metrics["weighted_rows"] += len(original)
        merged = Counter()
        for index,weight in original:
            merged[index] += weight
        divisor = reduce(gcd,merged.values(),den)
        den //= divisor
        rows = sorted((index,weight//divisor) for index,weight in merged.items())
        all_values = [den,len(rows)]
        exact, fractional = [],[den]
        prev = prev_exact = prev_fraction = 0
        for index,weight in rows:
            all_values.extend([index-prev,weight])
            prev = index
            if weight == den:
                exact.append(index-prev_exact)
                prev_exact = index
            else:
                fractional.extend([index-prev_fraction,weight])
                prev_fraction = index
        encoded = frame(all_values)
        metrics["row_bytes_before_interning"] += len(encoded)
        leaf_id = intern(leaves,encoded)
        use[leaf_id] += 1
        u = intern(units,frame([len(exact),*exact]))
        f = intern(fractions,frame([len(fractional),*fractional]))
        intern(pairs,frame([u,f]))
        return 2*leaf_id

    manifest = json.loads(MANIFEST.read_bytes())
    for part in manifest["ranges"]:
        assert part["first"] == len(roots)
        source, = [p for p in part["files"] if p["path"].endswith(".jsonl.gz")]
        path = WORKER/"forest/full22"/Path(source["path"]).name
        data = path.read_bytes()
        assert len(data) == source["bytes"] and sha256(data).hexdigest() == source["sha256"]
        metrics["original_gzip_bytes"] += len(data)
        for line in gzip.decompress(data).splitlines():
            word,tree = json.loads(line)
            assert words[len(roots)] == word
            roots.append(visit(tree))
        assert part["stop"] == len(roots)
    assert len(roots) == len(words) == 265779
    assert metrics["leaves"] == 295362 and metrics["branches"] == 29583
    report = dict(metrics)
    for name,table in (("leaf",leaves),("branch",branches),("unit",units),("fraction",fractions),("pair",pairs)):
        report[name+"_types"] = len(table)
        report[name+"_dictionary_bytes"] = sum(map(len,table))
    report["profiles"] = len(roots)
    report["distinct_roots"] = len(set(roots))
    report["root_bytes"] = sum(len(leb(r)) for r in roots)
    report["max_leaf_reuse"] = max(use.values())
    report["direct_bytes"] = report["leaf_dictionary_bytes"]+report["branch_dictionary_bytes"]+report["root_bytes"]
    report["factored_bytes"] = sum(report[k] for k in ("unit_dictionary_bytes","fraction_dictionary_bytes",
                                  "pair_dictionary_bytes","branch_dictionary_bytes","root_bytes"))
    print(json.dumps(report,indent=2))

if __name__ == "__main__":
    main()
