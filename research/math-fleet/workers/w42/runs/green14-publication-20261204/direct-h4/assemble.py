"""Reassemble a direct archived Green14 step while retaining all certified splits."""
import argparse
import hashlib
import json
import re
from pathlib import Path


base = Path(__file__).resolve().parent
prefix = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2"
cli = argparse.ArgumentParser()
cli.add_argument("--case", type=int, default=4)
cli.add_argument("--block", type=int, default=127)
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
    def encode(i):
        tag, params, children = nodes[i]
        if tag == "terminal":
            assert 0 <= params[0] < 2**32
            value, width = params[0] << 2, 34
        elif tag == "branch":
            assert 0 <= params[0] < 256
            value, width = 1 + (params[0] << 2), 10
        else:
            a, d = params[:2]
            assert 0 <= a < 256 and 0 <= d < 16
            value, width = (a << 2) + (d << 10), 14
            if tag == "forced":
                assert 0 <= params[2] < 256
                value, width = value + 2 + (params[2] << 14), 22
            else:
                assert tag == "conflict"
                value += 3
        depth = 1
        for child in children:
            child_value, child_width, child_depth = encode(child)
            value += child_value << width
            width += child_width
            depth = max(depth, child_depth + 1)
        return value, width, depth
    def decode_check(i, value):
        tag, params, children = nodes[i]
        actual = value % 4
        assert actual == ["terminal","branch","forced","conflict"].index(tag)
        if actual == 0:
            assert (value >> 2) % 2**32 == params[0]
            return value >> 34
        assert (value >> 2) % 256 == params[0]
        if actual == 1:
            rest = value >> 10
        else:
            assert (value >> 10) % 16 == params[1]
            if actual == 3:
                return value >> 14
            assert (value >> 14) % 256 == params[2]
            rest = value >> 22
        for child in children:
            rest = decode_check(child, rest)
        return rest
    output = [f"private def s{i} : State := {states[i]}\n" for i in sorted(keep)]
    for i in sorted(keep, reverse=True):
        if i in packets:
            bits, width, depth = encode(i)
            assert decode_check(i, bits) == 0
            output.append(f"private def packet{i} : Nat := 0x{bits:x}\n")
            output.extend(scoped)
            output.append(f"private theorem c{i} : Closed s{i} :=\n  validatesPacked_sound (check 218) (check_sound 218) {depth} packet{i} s{i} (by decide +kernel)\n")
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
    obstruct, outcome = outcome.split("private def Forces", 1)
    forces, endpoint = outcome.split("def endpointCase :", 1)
    _, endpoint = endpoint.split("  ∀ r : Fin 217 → Bool,\n", 1)
    facts, endpoint = endpoint.split("    r 108 = true →", 1)
    statement, endpoint = endpoint.split(" := by\n", 1)
    intros, endpoint = endpoint.split("\n", 1)
    assert intros.strip().startswith("intro r ") and intros.endswith("h108 h112 hgap noRed noBlue")
    prefix_names = intros.split()[2:-5]
    assert prefix_names and all(re.fullmatch(r"p\d+", n) for n in prefix_names)
    head, endpoint = endpoint.split("  have e217 : ext 217 = true := by rw [hext]; simp\n", 1)
    conversions, endpoint = endpoint.split("  have forces :", 1)
    for nm in prefix_names:
        num = nm[1:]
        assert re.search(rf"^  have e{num} : ext {num} = (true|false) := \(hc {num} \(by decide\)\)\.symm\.trans {nm}$", conversions, re.M)
    assert len(conversions.splitlines()) == len(prefix_names)
    arguments = " ".join("e" + nm[1:] for nm in prefix_names)
    expected = f"(obstructionFor ext {arguments})"
    assert endpoint.count(expected) == 1
    shared_endpoint = ("private theorem endpointTransfer :\n  ∀ r : Fin 217 → Bool,\n"
        "    (∀ c : Nat → Bool, (∀ i, i < 217 → r (Fin.ofNat 217 i) = c i) →\n"
        "      NoRedTriples c → NoBlueRuns c → Compatible initial c → False) →\n"
        "    r 108 = true →" + statement + " := by\n"
        "  intro r closed h108 h112 hgap noRed noBlue\n" + head
        + "  have e217 : ext 217 = true := by rw [hext]; simp\n"
        + "  have forces :" + endpoint.replace(expected, "(closed ext hc)"))
    if shared is None:
        shared = (common_code, close, note, forces, shared_endpoint)
        parts += [note, "namespace " + common, common_code.strip(), "", "private def splitClosed" + close.rstrip(),
                  "", (base / "certificate.lean").read_text().strip(), "",
                  "private def Forces" + forces.rstrip(), "", shared_endpoint.strip(), ""]
    assert shared == (common_code, close, note, forces, shared_endpoint)
    local_endpoint = "\n".join([f"def endpointCase : {ns[parent]}.{hyp} := by", intros,
        "  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue",
        "  intro ext hc", "  exact obstructionFor ext",
        *(f"    ((hc {nm[1:]} (by decide)).symm.trans {nm})" for nm in prefix_names)])
    parts += [f"namespace Heap{heap}", "", "private def splitHint" + hint_and_check.rstrip(), "",
              "private def prefix0" + prefix_code.rstrip(), "", compress("private def s0" + cert_code), "",
              "private def obstructionFor" + obstruct.rstrip(), "", local_endpoint, "", f"end Heap{heap}", ""]
    terms[key] = common + f".Heap{heap}.endpointCase"
parts += ["end " + common, ""]
for key in reversed(reductions):
    parent = key.rsplit(".", 1)[0]
    stmt_ns, hyp = parent.rsplit(".", 1)
    target = (ns.get(stmt_ns) or canonical) + "." + hyp
    premises = re.findall(r"H(\d+) →", re.search(r"^theorem main : (.+)$", sources[key], re.M).group(1))
    assert tuple(map(int,premises)) == tuple(range(1, len(premises)+1))
    subterms = [terms[key + ".H" + i] for i in premises]
    name = "OMA.solution" if parent == root else ns[key] + ".assembled"
    parts += [f"theorem {name} : {target} :=", "  " + ns[key] + ".main", *("    " + s for s in subterms), ""]
    terms[parent] = name
bytes_out = "\n".join(parts).encode()
args.output.mkdir(exist_ok=True, parents=True)
dest = args.output / f"{root}.lean"
dest.write_bytes(bytes_out)
print(json.dumps({"path": str(dest), "bytes": len(bytes_out), "sha256": hashlib.sha256(bytes_out).hexdigest(),
    "git_blob": hashlib.sha1(b"blob " + str(len(bytes_out)).encode() + b"\0" + bytes_out).hexdigest()}, indent=2))
