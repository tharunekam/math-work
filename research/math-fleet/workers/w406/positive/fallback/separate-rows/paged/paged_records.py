"""Bound proof-kernel lookup cost for each of the 2,926 original certificate rows."""
import argparse
import hashlib
import json
import re
from pathlib import Path

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def paged_records(rows, size):
    pages = [rows[i:i+size] for i in range(0, len(rows), size)]
    declarations = [
        f"private def recordPage{i} : Array Nat := #[" + ",".join(page) + "]"
        for i, page in enumerate(pages)
    ]

    def router(lo, hi, depth=0):
        if hi - lo == 1:
            return f"(recordPage{lo}[i % {size}]?).getD 0"
        mid = (lo+hi)//2
        return (f"if i < {mid*size} then " + router(lo, mid, depth+1) +
                " else " + router(mid, hi, depth+1))

    groups = []
    for lo in range(0, len(pages), 8):
        hi = min(lo + 8, len(pages))
        groups.append((lo*size, f"lookupRecords{lo}"))
        declarations.append(f"private def lookupRecords{lo} (i : Nat) : Nat := " + router(lo, hi))
    def route_groups(lo, hi):
        if hi-lo == 1:
            return groups[lo][1]+" i"
        mid = (lo+hi)//2
        return f"if i < {groups[mid][0]} then " + route_groups(lo,mid) + " else " + route_groups(mid,hi)
    declarations.append(f"private def record (i : Nat) : Nat :=\n  if i < {len(rows)} then "+
                        route_groups(0,len(groups))+" else 0")
    return "\n".join(declarations)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--page-size", type=int, default=16)
    args = parser.parse_args()
    root = args.folder
    source = (root/"Fast61.lean").read_text()
    assert git_blob(source.encode()) == "0581ae3bc39157722839bb2b7af5ce37d69b08bb"
    rows = json.loads((root/"joint-table.json").read_text())["rows"]
    assert len(rows) == 2926 and 4 <= args.page_size <= 64
    m = re.search(r"private def records : Array ℕ := #\[(.*?)\]\n",source,re.S)
    assert m and re.findall(r"0x[0-9a-fA-F]+",m[1]) == rows
    assert source.count("((records[i]?).getD 0)") == 1
    lookup = paged_records(rows,args.page_size)
    updated = (source[:m.start()] + lookup + "\n" + source[m.end():]).replace("((records[i]?).getD 0)","(record i)")
    assert len(updated.encode()) <= 524288
    (root/"Paged61.lean").write_text(updated)
    samples = [0,1,5,6,7,15,16,17,99,127,128,255,256,511,512,777,1023,1024,1535,1536,
               2047,2048,2520,2924,2925,2926,2927,2930,3008,65536]
    proof = ["import Init", "set_option maxRecDepth 131072", lookup]
    for i in samples:
        proof.append(f"private theorem word{i} : record {i} = " + (rows[i] if i < len(rows) else "0") + " := by decide +kernel")
    proof.append("theorem sourceTableBounds : record 2925 = " + rows[-1] +
                 " ∧ record 2926 = 0 := ⟨word2925,word2926⟩")
    proof.append("#print axioms sourceTableBounds")
    (root/"PageChecks.lean").write_text("\n".join(proof)+"\n")
    (root/"paged-source.json").write_text(json.dumps({
        "input_git_blob":git_blob(source.encode()),"output_git_blob":git_blob(updated.encode()),
        "output_sha256":hashlib.sha256(updated.encode()).hexdigest(), "bytes":len(updated.encode()),
        "rows":len(rows), "page_size":args.page_size, "pages":(len(rows)+args.page_size-1)//args.page_size,
        "word_indices_checked_by_literal_equality":samples,"data_words_preserved_in_order":True
    },indent=2)+"\n")
if __name__=="__main__":
    main()
