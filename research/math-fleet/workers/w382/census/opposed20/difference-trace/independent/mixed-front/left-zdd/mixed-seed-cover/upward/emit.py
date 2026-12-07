"""Emit the physical upward-closure shortcut and disjoint ordinary-kernel checks."""
from base64 import b64decode
from hashlib import sha256
import argparse
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
NS = "FourTermInterval.NearUp"


def module(out, name, imports, lines):
    (out / (name + ".lean")).write_text("\n".join([
        *("import "+m for m in imports), "", "namespace "+NS, "set_option maxRecDepth 131072",
        "set_option maxHeartbeats 0", *lines, "end "+NS, ""]), encoding="utf8")
    return name


def data(out):
    record = json.loads((HERE / "receipt.json").read_bytes())
    raw = b64decode((HERE / "table.b64").read_text().strip(), validate=True)
    assert len(raw) == record["bytes"] == 2**19 and sha256(raw).hexdigest() == record["sha256"]
    pages = []
    for page in range(64):
        bits = raw[page*8192:(page+1)*8192]
        entries = [hex(int.from_bytes(bits[i:i+32], "little")) for i in range(0,8192,32)]
        pages.append(module(out,f"NearUpData{page:02}",[],
                            [f"def page{page:02} : Array Nat := #[{','.join(entries)}]"]))
    main = module(out,"NearUpTable",["NearUp","Width23Core",*pages],[
        "private def table : Array (Array Nat) := #["+",".join(f"page{i:02}" for i in range(64))+"]",
        "def up (m : Nat) : Bool := ((table[(m >>> 16)%64]!)[(m >>> 8)%256]!).testBit (m%256)",
        "theorem all_positive : Positive22.all up = true := by decide +kernel"])
    return [*pages,main]


def cases(out, first, stop, size):
    names, spans = [], []
    for lo in range(first,stop,size):
        hi = min(lo+size,stop)
        th = f"check{lo}_{hi}"
        names.append(module(out,f"NearUpRange{lo:07}_{hi:07}",["NearUpTable"],[
            f"theorem {th} : ∀ x, {lo} ≤ x → x < {hi} → cell up x = true :=",
            f"  FourTermInterval.MaskCapacity.checked_block (start := {lo}) (length := {hi-lo}) (by decide +kernel)"]))
        spans.append((lo,hi,th))
    if first == 0 and stop == 2**22:
        joins = []
        while len(spans) > 1:
            following = []
            for i in range(0,len(spans),2):
                a, mid, left = spans[i]
                if i+1 == len(spans):
                    following.append(spans[i])
                    continue
                mid2, b, right = spans[i+1]
                assert mid == mid2
                th = f"joined{a}_{b}"
                joins.append(f"private theorem {th} : ∀ x, {a} ≤ x → x < {b} → cell up x = true := FourTermInterval.MaskCapacity.combine {left} {right}")
                following.append((a,b,th))
            spans = following
        joins.extend([f"theorem all_cells (m : Nat) (h : m < 2^22) : cell up m = true := {spans[0][2]} m (Nat.zero_le _) h",
                      "#print axioms all_cells"])
        names.append(module(out,"NearUpComplete",names,joins))
        source = HERE / "MixedFastPlan.lean"
        if source.resolve() != (out / source.name).resolve():
            shutil.copyfile(source,out/source.name)
        names.append("MixedFastPlan")
    return names


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    cli.add_argument("--first",type=int,default=0)
    cli.add_argument("--stop",type=int,default=2**22)
    cli.add_argument("--size",type=int,default=4096)
    args=cli.parse_args()
    assert 0 <= args.first < args.stop <= 2**22 and args.size>0
    args.out.mkdir(parents=True,exist_ok=True)
    if (HERE / "NearUp.lean").resolve() != (args.out / "NearUp.lean").resolve():
        shutil.copyfile(HERE / "NearUp.lean",args.out / "NearUp.lean")
    for m in ["NearUp",*data(args.out),*cases(args.out,args.first,args.stop,args.size)]:
        print(m)
