"""Reassemble a direct archived Green14 step while retaining all certified splits."""
import argparse
import hashlib
import json
import re
from pathlib import Path


base = Path(__file__).resolve().parent
prefix = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2"
cli = argparse.ArgumentParser()
cli.add_argument("--case", type=int, default=3)
cli.add_argument("--block", type=int, default=31)
cli.add_argument("--input", type=Path, default=base / "inputs")
cli.add_argument("--output", type=Path, default=base / "proofs")
args = cli.parse_args()
root = prefix + f".H{args.case}"
canonical = "OMA.R_" + prefix.replace(".", "_")
common = f"OMA.W315Gap112Case{args.case}Certificate"
scoped = ["set_option maxHeartbeats 0 in", "set_option maxRecDepth 30000 in"]
rows = json.loads((args.input / "manifest.json").read_text())
sources = {}
for row in rows:
    data = (args.input / f"{row['seq']}.lean").read_bytes()
    assert hashlib.sha256(data).hexdigest() == row["sha256"]
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == row["git_blob"]
    key = Path(row["path"]).stem
    sources[key] = data.decode()
reductions = sorted((k for k in sources if re.search(r"\.R\d+$", k)), key=lambda k: (len(k), k))
leaves = sorted(set(sources) - set(reductions))
ns = {k: "OMA.W315Gap112Cases" + k[len(prefix):].replace(".", "") for k in reductions}


def compress(body):
    state_text, proof_text = body.split(" : Closed ", 1)
    states = {int(i): expr for i, expr in re.findall(r"^private def s(\d+) : State := (.*)$", state_text, re.M)}
    proofs = {int(i): expr for i, expr in re.findall(r"^private def c(\d+) : Closed s\1 :=\n  (.*)$", body, re.M)}
    assert set(states) == set(proofs)
    nodes = {}
    for i, expr in proofs.items():
        terms = expr.replace("(by decide +kernel)", "").split()
        name, rest = terms[0], terms[1:]
        if name == "check_sound":
            assert rest[:2] == ["218", f"s{i}"] and len(rest) == 3
            nodes[i] = ("terminal", (int(rest[2]),), ())
            continue
        assert rest.pop(0) == f"s{i}"
        if name == "splitClosed":
            p, left, right = rest
            nodes[i] = ("branch", (int(p),), (int(left[1:]), int(right[1:])))
            assert states[int(left[1:])] == f"choose s{i} {p}" and states[int(right[1:])] == f"erase s{i} {p}"
        elif name == "forceClosed":
            a, d, p, child = rest
            nodes[i] = ("forced", (int(a), int(d), int(p)), (int(child[1:]),))
            assert states[int(child[1:])] == f"choose s{i} {p}"
        else:
            assert name == "conflictClosed" and len(rest) == 2
            nodes[i] = ("conflict", tuple(map(int, rest)), ())
    sizes = {}
    for i in sorted(nodes, reverse=True):
        sizes[i] = 1 + sum(sizes[j] for j in nodes[i][2])
    assert sizes[0] == len(nodes)
    keep, packets = set(), set()
    def partition(i):
        keep.add(i)
        if sizes[i] <= args.block:
            packets.add(i)
        else:
            for j in nodes[i][2]:
                partition(j)
    partition(0)
    def tree(i, indent=""):
        tag, params, children = nodes[i]
        start = "(" + "." + tag + " " + " ".join(map(str, params))
        if not children:
            return start + ")"
        return start + "\n" + ("\n").join(indent + "  " + tree(j, indent + "  ") for j in children) + ")"
    output = [f"private def s{i} : State := {states[i]}\n" for i in sorted(keep)]
    for i in sorted(keep, reverse=True):
        if i in packets:
            output.append(f"private def packet{i} : Certificate :=\n  {tree(i, '  ')}\n")
            output.extend(scoped)
            output.append(f"private theorem c{i} : Closed s{i} :=\n  validates_sound (check 218) (check_sound 218) packet{i} s{i} (by decide +kernel)\n")
        else:
            if "(by decide +kernel)" in proofs[i]:
                output.extend(scoped)
            output.append(f"private theorem c{i} : Closed s{i} :=\n  {proofs[i]}\n")
    return "\n".join(output)


parts = ["import OMAReductions.R_" + prefix.replace(".", "_"), "import Mathlib", ""]
for key in reductions:
    code = sources[key]
    _, text = code.split("import Mathlib\n", 1)
    for k in sorted(reductions, key=len, reverse=True):
        text = text.replace("OMA.R_" + k.replace(".", "_"), ns[k])
    parts += [text.strip(), ""]
shared = None
terms = {}
for key in leaves:
    raw = sources[key]
    old_ns = re.search(r"^namespace OMA\.W315Gap112Heap(\d+)$", raw, re.M)
    heap = old_ns.group(1)
    head, body = raw.split(old_ns.group() + "\n")
    note = head[head.index("/-!"):].strip()
    body, decl = body.split(f"end OMA.W315Gap112Heap{heap}\n")
    parent, hyp = key.rsplit(".", 1)
    assert decl.strip() == f"theorem OMA.solution : OMA.R_{parent.replace('.', '_')}.{hyp} := OMA.W315Gap112Heap{heap}.endpointCase"
    common_code, tail = body.split("private def splitHint", 1)
    hint_and_check, tail = tail.split("private def splitClosed", 1)
    close, tail = tail.split("private def prefix0", 1)
    prefix_code, tail = tail.split("private def s0", 1)
    cert_code, outcome = tail.split("private def obstructionFor", 1)
    if shared is None:
        shared = (common_code, close, note)
        parts += [note, "namespace " + common, common_code.strip(), "", "private def splitClosed" + close.rstrip(),
                  "", (base / "certificate.lean").read_text().strip(), ""]
    assert shared == (common_code, close, note)
    parts += [f"namespace Heap{heap}", "", "private def splitHint" + hint_and_check.rstrip(), "",
              "private def prefix0" + prefix_code.rstrip(), "", compress("private def s0" + cert_code), "",
              "private def obstructionFor" + outcome.rstrip(), "", f"end Heap{heap}", ""]
    terms[key] = common + f".Heap{heap}.endpointCase"
parts += ["end " + common, ""]
for key in reversed(reductions):
    parent = key.rsplit(".", 1)[0]
    stmt_ns, hyp = parent.rsplit(".", 1)
    target = (ns.get(stmt_ns) or canonical) + "." + hyp
    subterms = [terms[key + ".H" + str(i)] for i in range(1, 5)]
    name = "OMA.solution" if parent == root else ns[key] + ".assembled"
    parts += [f"theorem {name} : {target} :=", "  " + ns[key] + ".main", *("    " + s for s in subterms), ""]
    terms[parent] = name
bytes_out = "\n".join(parts).encode()
args.output.mkdir(exist_ok=True, parents=True)
dest = args.output / f"{root}.lean"
dest.write_bytes(bytes_out)
print(json.dumps({"path": str(dest), "bytes": len(bytes_out), "sha256": hashlib.sha256(bytes_out).hexdigest(),
    "git_blob": hashlib.sha1(b"blob " + str(len(bytes_out)).encode() + b"\0" + bytes_out).hexdigest()}, indent=2))
