"""Generate the complete signed row ledger from the immutable 53-point witness."""
import gzip
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "prefix-energy-refinement/certificate53.json.gz"
SOURCE_SHA = "630f14a887d2aa5464d53614ba91c64413d64bd6f1b39f088bbdf35b9cba3a3b"


def integer(n):
    assert type(n) is int
    return str(n) if n >= 0 else f"({n})"


def render(tag, index):
    family, *args = tag
    if family == "five":
        assert len(args) == 1 and len(args[0]) == 5
        return ".five [" + ",".join(map(integer,args[0])) + "]"
    if family == "spectrum":
        key, center = args
        return f".spectrum {index[key]} {integer(center)}"
    if family in {"fixedsum", "fixeddiff"}:
        return f".fixed .{family[5:]} {args[0]}"
    if family == "pair":
        axis, target, side, mask = args
        assert axis in {"sum","diff"} and side in {"upper","lower"}
        return f".pair .{axis} {target} .{side} {hex(int(mask,16))}"
    assert family in {"card","one","parity","mass","dmass","odd","m1","m2","quad"}
    return "." + family + "".join(" "+integer(i) for i in args)


def main():
    compressed = SOURCE.read_bytes()
    assert hashlib.sha256(compressed).hexdigest() == SOURCE_SHA
    cert = json.loads(gzip.decompress(compressed))
    keys = sorted(cert["tables"])
    assert len(keys) == 24 and cert["denominator"] == 10**26
    index = {k:i for i,k in enumerate(keys)}
    data = cert["dual"]
    assert len(data) == 1517
    tags = [f"  ({render(tag,index)}, {integer(m)})" for tag,m in data]
    records = ROOT / "Certificate53Records.lean"
    sections = ["import Decode53", "namespace Erdos28.Sparse53.Cert53",
                "set_option maxRecDepth 100000"]
    names = []
    for start in range(0,len(tags),32):
        name = f"part{start//32:02d}"
        names.append(name)
        sections.append(f"def {name} : List Record := [\n"+",\n".join(tags[start:start+32])+"]")
    sections.append("def groups : List (List Record) := [\n  "+", ".join(names)+"]")
    sections.append("def ledger : List Record := groups.flatten")
    sections.append("end Erdos28.Sparse53.Cert53")
    records.write_text("\n\n".join(sections)+"\n")
    receipt = {"witness_sha256":SOURCE_SHA,
               "records_sha256":hashlib.sha256(records.read_bytes()).hexdigest(),
               "records":len(tags),"groups":len(names),
               "counts":dict(sorted(Counter(tag[0] for tag,_ in data).items())),
               "spectral_index":keys}
    (ROOT/"records-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")


if __name__ == "__main__":
    main()
