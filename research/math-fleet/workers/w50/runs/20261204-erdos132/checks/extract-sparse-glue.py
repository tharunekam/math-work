"""Extract the exact 434 public obstruction identities needed after sparse matching gluing."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path

from emit_reflected_patterns import encode

def packed(pattern):
    seen = {}
    out = 0
    for label in pattern:
        out = 6*out + seen.setdefault(label, len(seen))
    return out

def unpack(value, length):
    result = []
    for _ in range(length):
        result.append(value % 6)
        value //= 6
    assert value == 0
    return result[::-1]

def permutations(n):
    edges = list(itertools.combinations(range(n), 2))
    loc = {edge:i for i, edge in enumerate(edges)}
    for perm in itertools.permutations(range(n)):
        yield tuple(loc[tuple(sorted((perm[i], perm[j])))] for i,j in edges)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("level5", type=Path)
    parser.add_argument("level6", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    args.out.mkdir(parents=True, exist_ok=True)
    assert hashlib.file_digest(args.level6.open("rb"), "sha256").hexdigest() == manifest["primary_six_site_source_sha256"]
    expected5 = dict(manifest["fiveObstructions"])
    expected6 = set(manifest["sixCover"])
    source5 = [json.loads(line) for line in args.level5.read_text().splitlines()]
    perms5 = list(permutations(5))
    perms6 = list(permutations(6))
    records = []
    for code, index in sorted(expected5.items()):
        row = source5[index]
        assert row["n"] == 5 and code == min(packed([row["pattern"][i] for i in q]) for q in perms5)
        records.append((5,code,index,row))
    lookup = {}
    for code in sorted(expected6):
        pattern = unpack(code,15)
        for q in perms6:
            k = packed(pattern[i] for i in q)
            assert k not in lookup or lookup[k] == code
            lookup[k] = code
    found = set()
    with gzip.open(args.level6,"rt") as stream:
        for index,line in enumerate(stream):
            # The pattern is in the fixed leading fields, before the large polynomial multipliers.
            prefix = line.partition('"pattern":[')[2].partition(']')[0]
            if not prefix:
                row = json.loads(line)
                pattern = row["pattern"]
            else:
                pattern = list(map(int,prefix.split(",")))
            if len(pattern) != 15:
                continue
            code = lookup.get(packed(pattern))
            if code is None:
                continue
            assert code not in found
            found.add(code)
            row = json.loads(line)
            assert row["n"] == 6 and row["pattern"] == pattern
            records.append((6,code,index,row))
    assert found == expected6
    records.sort()
    (args.out / "selected.jsonl").write_text("".join(json.dumps([n,code,i,row],separators=(",",":"))+"\n" for n,code,i,row in records))
    for page in range((len(records)+3)//4):
        lines = ["import ReflectedGramCore","","namespace Erdos132.ReflectedPattern.SparseGluing", "set_option maxRecDepth 300000","set_option maxHeartbeats 0","set_option maxMemory 5500",""]
        for n,code,_,r in records[page*4:page*4+4]:
            k = max(r["pattern"])+1
            ident = f"r{n}_{code}"
            lines += [f"def {ident} : Certificate := {encode(r,n,k)}",
                      f"theorem {ident}_checked : checked {n} {k} {ident} = true := by decide +kernel",
                      f"#print axioms {ident}_checked",""]
        lines += ["end Erdos132.ReflectedPattern.SparseGluing",""]
        (args.out / f"SparseGlueObstructions{page:03}.lean").write_text("\n".join(lines))
    print(f"Extracted {len(expected5)} five-site and {len(expected6)} six-site public obstructions",flush=True)

if __name__ == "__main__":
    main()
