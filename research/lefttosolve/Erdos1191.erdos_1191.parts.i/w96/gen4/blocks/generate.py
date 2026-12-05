"""Generate one kernel pilot or a complete collection of independent Lean gap shards."""
import argparse
import json
from pathlib import Path
from endpoints import render_endpoints


def literals(numbers):
    return "[" + ",".join(map(str, numbers)) + "]"


def tree(groups, lo, hi):
    """Lookup uses at most ceil(log2(modulus)) kernel integer comparisons."""
    if hi == lo+1:
        return literals(groups[lo])
    mid = (lo+hi)//2
    return f"(if r < {mid} then {tree(groups,lo,mid)} else {tree(groups,mid,hi)})"


def combine(lo, hi, names):
    if hi-lo == 1:
        return names[lo]
    mid = (lo+hi)//2
    return f"(join (mid := {mid}) {combine(lo,mid,names)} {combine(mid,hi,names)})"


def write_module(folder, name, imports, body):
    text = "\n".join("import "+m for m in imports) + "\n\n"
    text += "/-! Generated exact residue certificate. -/\n\n"
    text += "namespace W96Generated\nopen W96ResidueCertificate\n"
    text += "set_option maxHeartbeats 12000000\nset_option maxRecDepth 65536\n\n"
    (folder / (name+".lean")).write_text(text+body+"\n\nend W96Generated\n")


def generate(packet, m, dest, pilot, chunk):
    if m < 2 or chunk < 1 or not 0 <= pilot < m:
        raise ValueError("invalid modulus, chunk size, or pilot residue")
    data = json.loads(Path(packet).read_text())
    marks = data["marks"]
    if not marks or marks != sorted(set(marks)) or marks[0] < 0:
        raise ValueError("expected distinct increasing natural marks")
    groups = [[] for _ in range(m)]
    for x in marks:
        groups[x % m].append(x)
    dest.mkdir(parents=True, exist_ok=True)
    body = (f"def marks : List ℕ := {literals(marks)}\n\n"
            f"def bucket (r : ℕ) : List ℕ := {tree(groups,0,m)}\n\n"
            f"abbrev passed (r : ℕ) : Prop := check {m} bucket marks r = true\n\n"
            f"theorem covered : covers {m} bucket marks = true := by decide +kernel")
    write_module(dest,"W96GeneratedData",["W96ResidueAssembly"],body)
    write_module(dest,"W96GeneratedPilot",["W96GeneratedData"],
                 f"theorem pilot : passed {pilot} := by decide +kernel")
    statement, proof = render_endpoints(data)
    write_module(dest, "W96GeneratedEndpoints", ["W96GeneratedData", "W69Compact"], proof)
    return statement


def write_all(m, chunk, dest, statement):
    names = {}
    for start in range(0,m,chunk):
        stop = min(start+chunk,m)
        rows = {}
        decls = []
        for r in range(start,stop):
            rows[r] = f"leaf{r}"
            decls.append(f"private theorem leaf{r} : Interval passed {r} {r+1} :=\n"
                         f"  single (r := {r}) (by decide +kernel)")
        name = f"W96GeneratedBlock{start}"
        names[start] = name
        decls.append(f"theorem block{start} : Interval passed {start} {stop} :=\n"
                     f"  {combine(start,stop,rows)}")
        write_module(dest,name,["W96GeneratedData"],"\n\n".join(decls))
    def aggregate(starts):
        if len(starts) == 1:
            return "block"+str(starts[0])
        middle = len(starts)//2
        return f"(join (mid := {starts[middle]}) {aggregate(starts[:middle])} {aggregate(starts[middle:])})"
    expr = aggregate(sorted(names))
    write_module(dest,"W96GeneratedSidon",list(names.values()),
                 f"theorem certified : IsSidon {{x : ℕ | x ∈ marks}} :=\n"
                 f"  sidon_of_interval (m := {m}) (by decide) bucket marks covered {expr}")

    write_module(dest, "W96GeneratedPrefix", ["W96GeneratedSidon", "W96GeneratedEndpoints"],
                 f"theorem prefix : {statement} := prefix_of_sidon certified")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("packet", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--modulus", type=int, required=True)
    ap.add_argument("--pilot", type=int, default=0)
    ap.add_argument("--chunk", type=int, default=32)
    ap.add_argument("--all", action="store_true", help="also generate all shards and their final theorem")
    opts = ap.parse_args()
    statement = generate(opts.packet, opts.modulus, opts.output, opts.pilot, opts.chunk)
    if opts.all:
        write_all(opts.modulus, opts.chunk, opts.output, statement)
    print(f"Generated sources for {statement} with modulus {opts.modulus}.")
