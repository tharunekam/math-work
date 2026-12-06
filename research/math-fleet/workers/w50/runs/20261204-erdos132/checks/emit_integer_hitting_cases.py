"""Emit compact independently checkable Lean modules from a public Gram bank."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from emit_reflected_patterns import encode
from verify_integer_hitting_bank import check


def render(n, k, name, items):
    lines = ["import IntegerCasesCore", "", f"namespace Erdos132.IntegerGram.{name}", "",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 65000", ""]
    for i, row in enumerate(items):
        slots = check(row, return_slots=True)
        trial = ",".join(hex(x) for x in slots)
        lines.extend([f"def row{i} : CheckedCase {n} {k} :=",
                      f"  ⟨{encode(row,n,k)},", f"    [{trial}], by decide +kernel⟩", ""])
    names = ",".join(f"row{i}" for i in range(len(items)))
    words = ",".join(str(sum(c << (3*i) for i,c in enumerate(row["pattern"]))) for row in items)
    lines.extend([f"def bank : List (CheckedCase {n} {k}) := [{names}]", "",
                  f"theorem size : bank.length={len(items)} := by decide +kernel",
                  f"theorem words : bankWords bank=[{words}] := by decide +kernel",
                  "#print axioms bank", "#print axioms size", "#print axioms words", f"end Erdos132.IntegerGram.{name}", ""])
    return "\n".join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bank", type=Path); p.add_argument("out", type=Path)
    p.add_argument("sites", type=int); p.add_argument("colours", type=int)
    p.add_argument("--first", type=int, default=0); p.add_argument("--count", type=int)
    p.add_argument("--chunk-size", type=int, default=24)
    a = p.parse_args()
    if a.chunk_size <= 0 or a.first < 0:
        raise ValueError("Chunk size must be positive and first offset nonnegative")
    a.out.mkdir(exist_ok=True, parents=True)
    manifest=[]; batch=[]; cursor=0; included=0
    def flush():
        first=a.first+included-len(batch)
        name=f"TrialN{a.sites}K{a.colours}From{first:06d}"
        source=render(a.sites,a.colours,name,batch)
        (a.out/(name+".lean")).write_bytes(source.encode("utf-8"))
        manifest.append({"module":name,"first":first,"count":len(batch),
                         "source_sha256":hashlib.sha256(source.encode("utf-8")).hexdigest()})
        batch.clear()
    opener=gzip.open if a.bank.suffix==".gz" else open
    with opener(a.bank,"rt") as f:
        for line in f:
            row=json.loads(line)
            if row["n"]!=a.sites or max(row["pattern"])+1!=a.colours:
                continue
            cursor+=1
            if cursor<=a.first:
                continue
            if a.count is not None and included>=a.count:
                break
            included+=1; batch.append(row)
            if len(batch)==a.chunk_size:
                flush()
    if batch:
        flush()
    if not included or (a.count is not None and included!=a.count):
        raise ValueError("Requested row interval not present in public bank")
    (a.out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")

if __name__=="__main__":
    main()
