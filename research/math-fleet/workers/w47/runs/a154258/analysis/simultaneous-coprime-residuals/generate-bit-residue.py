"""Give the kernel a single verifiable conflict or descent witness per bad residue."""

import importlib.util
import json
import sys
from pathlib import Path


def helper(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name+".py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


catalog = helper("generate-residue-instances")
core = helper("generate-core-coprime")


def blocking_action(i, a, current, children, states, atoms):
    q, r = atoms[a]
    for b in current:
        if atoms[b][0] == q and atoms[b][1] != r:
            return 2 * b
    allowed = set(current) | {a}
    for j in children:
        if j < i and set(states[j][0]) <= allowed:
            return 2 * j + 1
    raise ValueError((i, a))


def emit(key, graph, out):
    _, parity = map(int, key.split("-"))
    ns = f"A154258.ResidueCertificate.Catalog8Parity{parity}.Directed"
    prefix = f"BitCatalog8Parity{parity}"
    states, atoms, bad = graph["states"], graph["atoms"], graph["bad"]
    names, rowids, codes = [], [], []
    rows = len(bad)
    codebits = (max(len(states), len(atoms)) * 2 + 1).bit_length()
    for i, (assumptions, r, children) in enumerate(states):
        names.append(sum(1 << a for a in set(assumptions)))
        rowids.append(r)
        c = [1 + blocking_action(i, a, assumptions, children, states, atoms) for a in bad[r]]
        codes.append(core.packed(c, codebits))
    bs = 24
    bits = max(map(len, bad)) * codebits
    atom_bits = max(1, len(atoms).bit_length())
    reject_bits = atom_bits * max(map(len, bad))

    def blocks(norm, width):
        return catalog.array(hex(core.packed(norm[i:i+bs], width)) for i in range(0,len(norm),bs))

    d = f"""
def maskData : Array Nat := {blocks(names,len(atoms))}
def rowData : Array Nat := {blocks(rowids,(rows-1).bit_length())}
def codeData : Array Nat := {blocks(codes,bits)}
def mask (i : Nat) := slot {len(atoms)} (i % {bs}) maskData[i / {bs}]!
def row (i : Nat) := slot {(rows-1).bit_length()} (i % {bs}) rowData[i / {bs}]!
def bad (r : Nat) : List Nat :=
  let j := rowId r
  let c := slot {reject_bits} (j.val % 96) (rejectBlocks[j.val / 96]!)
  indices {atom_bits} {max(map(len,bad))} c
def atom (a : Nat) : Condition := atoms[a]!
def actions (i : Nat) : List (Nat × Nat) :=
  let c := slot {bits} (i % {bs}) codeData[i / {bs}]!
  (bad (row i)).zip (indices {codebits} {max(map(len,bad))} c)
def valid (i : Nat) : Bool := BitCover.validNode atom mask row bad actions i
"""
    base = prefix + "Data"
    units = [core.module(out,base,[f"Catalog8Parity{parity}Index","BitResidueCover","CoreCandidateCatalog"],ns,d)]
    leaves = []
    for lo in range(0,len(states),32):
        hi = min(lo+32,len(states))
        check, name = catalog.range_certificate("passes","valid",hi-lo,8,lo)
        units.append(core.module(out,prefix+f"Cases{lo:04}",[base],ns,check))
        leaves.append((lo,hi,name))
    merge,allname = catalog.merge_ranges("group","valid",leaves)
    root = graph["root"]
    end = merge + f"""
theorem allValid (i : Nat) (h : i ≤ {root}) : valid i = true :=
  {allname} i (Nat.zero_le _) (by omega)
theorem covers (n : Nat) : ∃ r, ∀ c ∈ conflicts (rowId r), ¬holds n c := by
  obtain ⟨r,h⟩ := BitCover.covered atom mask row bad actions {root} allValid (by decide +kernel) n
  refine ⟨r,?_⟩
  intro c hc
  change c ∈ (bad r).map atom at hc
  obtain ⟨a,ha,hc⟩ := List.mem_map.mp hc
  exact hc ▸ h a ha
#print axioms covers
"""
    units.append(core.module(out,prefix,units[1:],ns,end))
    return units


if __name__=="__main__":
    data,out=map(Path,sys.argv[1:])
    for key,graph in json.loads(data.read_text()).items():
        if key.startswith("8-"):
            units=emit(key,graph,out)
            (out/("bit-"+key+"-order.txt")).write_text("\n".join(units)+"\n")
