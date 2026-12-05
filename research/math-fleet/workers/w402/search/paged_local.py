"""Group finite kernel checks without repeating identical helper declarations."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re


def append_tree(terms):
    """Compose consecutive intervals using the existing, proved Segment append."""
    if len(terms) == 1:
        return terms[0]
    half = len(terms) // 2
    left = append_tree(terms[:half])
    right = append_tree(terms[half:])
    return f"(append {left} {right})"


def pack_page_sources(original):
    start = original.index("set_option maxRecDepth", original.index("private theorem append"))
    end = original.index("private theorem allRows", start)
    match = re.search(r"private theorem allRows \(i : Fin (\d+)\)", original[end:])
    if match is None:
        raise ValueError("missing global row count")
    total = int(match.group(1))
    options = ["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in"]
    out = ["private theorem eightBlocks {a : ℕ}"]
    for i in range(8):
        offset = "a" if i == 0 else f"(a+{16*i})"
        out.append(f"    (h{i} : Segment {offset} 16)")
    out.extend(["    : Segment a 128 :=", "  " + append_tree([f"h{i}" for i in range(8)]), ""])
    pages = []
    earlier = 0
    while total - earlier >= 128:
        name = f"page{len(pages)}"
        out.extend([*options, f"private theorem {name} : Segment {earlier} 128 :=",
                    "  eightBlocks", *["    (by decide +kernel)" for _ in range(8)], ""])
        pages.append(name)
        earlier += 128
    while earlier < total:
        length = min(16, total - earlier)
        name = f"page{len(pages)}"
        out.extend([*options, f"private theorem {name} : Segment {earlier} {length} := by",
                    "  decide +kernel", ""])
        pages.append(name)
        earlier += length
    proof = append_tree(pages)
    suffix = original[end:]
    suffix, replacements = re.subn(r"  simpa using block\d+ i", "  simpa using " + proof + " i", suffix)
    if replacements != 1:
        raise ValueError("global coverage must use exactly one interval certificate")
    # Keep individual cells directly accessible to the Lean kernel. Grouping
    # four per line changes only whitespace in these literal arrays.
    def bank(m):
        words = re.findall(r'"([A-Za-z0-9+/\-_]+)"', m[2])
        if not words or len(words) > 32:
            raise ValueError("unexpected certificate bank")
        known = re.sub(r'"[A-Za-z0-9+/\-_]+"|[,\s]', '', m[2])
        if known:
            raise ValueError("unexpected token inside a bank")
        rows = [", ".join('"'+x+'"' for x in words[i:i+4]) for i in range(0,len(words),4)]
        return m[1] + ",\n  ".join(rows) + "]"
    prefix, count = re.subn(r"(private def bank\d+ : Array String := #\[\n  )([^\]]+)\]", bank, original[:start])
    if count != (total+31)//32:
        raise ValueError("bank count did not match the global theorem")
    result = prefix + "\n".join(out) + "\n" + suffix
    assert re.findall(r'"([^"]*)"', original) == re.findall(r'"([^"]*)"',result)
    return total,result


def produce(source,destination):
    raw=source.read_bytes()
    if source.suffix==".gz":
        raw=gzip.decompress(raw)
    rows,text=pack_page_sources(raw.decode())
    encoded=text.encode()
    output=gzip.compress(encoded,compresslevel=6,mtime=0) if destination.suffix==".gz" else encoded
    destination.write_bytes(output)
    return {"rows":rows, "old_bytes":len(raw), "new_bytes":len(encoded),
            "sha256":hashlib.sha256(encoded).hexdigest()}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    print(json.dumps(produce(args.input,args.output)))
