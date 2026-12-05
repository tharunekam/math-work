"""Assemble the standalone H2 proof from the unit-specific CNF and its positive LRAT.

The argument reference is W93's canonical 517826-byte standalone H3 proof,
Git blob a98d515f88361fc107d8488eb18a7c17e8300038. The input LRAT uses
the original clause IDs and variables of ../cert/geometric_cnf.py.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cert"))
from geometric_cnf import instance

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2"
REFERENCE = "a54f8f786691aebd4417c28b8680467b42e1a58cc816d94bf9c7769b0926530a"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_certificate(path, geometry=None):
    variables, geometric = instance() if geometry is None else geometry
    clauses = {i: row for i, (_, row) in enumerate(geometric, 1)}
    boundary = len(clauses)
    hints = {}
    empty = None
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as handle:
        for line in handle:
            tok = line.split()
            if not tok or tok[0] == "c" or tok[1] == "d":
                continue
            vals = list(map(int, tok))
            split = vals.index(0, 1)
            i = vals[0]
            clause = vals[1:split]
            reasons = vals[split+1:-1]
            check(vals[-1] == 0 and i > boundary and i not in clauses, "bad LRAT row ID")
            check(all(j in clauses and 0 < j < i for j in reasons), "invalid LRAT hint")
            clauses[i], hints[i] = clause, reasons
            if not clause:
                empty = i
                break
    check(empty is not None, "expected an empty clause")
    needed = set()
    stack = [empty]
    while stack:
        i = stack.pop()
        if i not in needed:
            needed.add(i)
            stack.extend(hints.get(i, []))
    originals = sorted(i for i in needed if i <= boundary)
    learned = sorted(i for i in needed if i > boundary)
    ordered = originals + learned
    remap = {i: j for j, i in enumerate(ordered)}
    used = sorted({abs(lit) for i in ordered for lit in clauses[i]})
    dense = {v: j for j, v in enumerate(used)}
    physical = []
    for idx in used:
        kind, a, b, c = variables[idx-1]
        physical.append((4096 if kind == "auxiliary" else 0) + 256*a + 16*b + c)
    rows = [[2*dense[abs(lit)] + (lit > 0) for lit in clauses[i]] for i in ordered]
    reasons = [[remap[j] for j in hints[i]] for i in learned]
    for i, reason in enumerate(reasons, len(originals)):
        false = set(rows[i])
        for k, j in enumerate(reason):
            check(j < i and not any((lit ^ 1) in false for lit in rows[j]), "invalid antecedent")
            free = [lit for lit in rows[j] if lit not in false]
            if k+1 == len(reason):
                check(not free, "missing final conflict")
            else:
                check(len(free) == 1, "antecedent does not propagate")
                false.add(free[0] ^ 1)
        check(reason, "no conflict hints")
    return physical, rows, reasons


def packed(values, width):
    return sum(v << (i * width) for i, v in enumerate(values))


def array(name, values):
    return f"def {name} : Array Nat := #[" + ",".join(map(hex, values)) + "]\n"


def rows_table(name, words, page=128):
    pages = [words[i:i+page] for i in range(0, len(words), page)]
    def select(lo, hi):
        if hi-lo == 1:
            return name+str(lo)
        mid = (lo+hi)//2
        return f"(if i < {mid*page} then {select(lo, mid)} else {select(mid, hi)})"
    return "".join(array(name+str(i), row) for i,row in enumerate(pages)) + (
        f"def {name}Read (i : Nat) := ({select(0,len(pages))}).getD (i % {page}) 0\n")


def tiered(name, rows, common_bits, rare_bits, block):
    width = max((max(r, default=0) for r in rows)).bit_length()
    common_size, rare_size = 2**common_bits, 2**rare_bits
    words, first, second = [], [], []
    for start in range(0,len(rows),block):
        group = rows[start:start+block]
        freq = Counter(v for row in group for v in row)
        keys = sorted(freq, key=lambda v: (-freq[v],v))
        a, b = keys[:common_size], keys[common_size:common_size+rare_size]
        first.append(packed(a,width))
        second.append(packed(b,width))
        codes = {v: (common_bits + 1, i*2) for i,v in enumerate(a)}
        codes.update({v: (rare_bits+2, i*4+1) for i,v in enumerate(b)})
        for row in group:
            word = 1
            for value in reversed(row):
                bits, c = codes.get(value, (width+2, value*4+3))
                word = (word << bits) + c
            words.append(word)
    lookup = rows_table(name,words) + array(name+"A",first) + array(name+"B",second)
    decode = f"""def {name}Decode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> ({width} * ((x >>> 1) % {common_size}))) % {2**width}) :: {name}Decode p q n (x >>> {common_bits+1})
    else if x % 4 = 1 then ((q >>> ({width} * ((x >>> 2) % {rare_size}))) % {2**width}) :: {name}Decode p q n (x >>> {rare_bits+2})
    else ((x >>> 2) % {2**width}) :: {name}Decode p q n (x >>> {width+2})
def {name}List (i : Nat) := {name}Decode ({name}A.getD (i / {block}) 0) ({name}B.getD (i / {block}) 0) {max(map(len,rows))} ({name}Read i)
"""
    # Independently round-trip each packed Lean numeral before any source is emitted.
    mask = 2**width-1
    for i,(code,expected) in enumerate(zip(words,rows)):
        decoded = []
        while code > 1:
            if code % 2 == 0:
                rank=(code >> 1) % common_size
                decoded.append((first[i//block] >> (width*rank)) & mask)
                code >>= common_bits+1
            elif code % 4 == 1:
                rank=(code >> 2) % rare_size
                decoded.append((second[i//block] >> (width*rank)) & mask)
                code >>= rare_bits+2
            else:
                decoded.append((code >> 2) & mask)
                code >>= width+2
        check(code==1 and decoded==expected, f"{name} row {i} round-trip failed")
    return lookup + decode


def shards(start, stop, step, geometry):
    tag, prop, proof, join, depth = (("source","SourceSlice","sourceChecked","sourceJoin",50000)
        if geometry else ("slice","Slice","sliceOfCheck","joinSlices",100000))
    text, leaves = [], []
    for a in range(start,stop,step):
        b = min(a+step,stop)
        text.append(f"set_option maxRecDepth {depth} in\nset_option maxHeartbeats 0 in\n"
                    f"def {tag}{a} : PLift ({prop} {a} {b}) := ⟨{proof} (n := {b-a}) (by decide +kernel)⟩\n")
        leaves.append(tag+str(a)+".down")
    while len(leaves) > 1:
        leaves = [f"({join} {leaves[i]} {leaves[i+1]})" if i+1 < len(leaves) else leaves[i]
                  for i in range(0,len(leaves),2)]
    return "".join(text),leaves[0]


def assemble(reference, certificate):
    check(sha256(reference.read_bytes()).hexdigest() == REFERENCE, "unexpected reference proof")
    original = reference.read_text()
    physical, rows, hints = read_certificate(certificate)
    n = len(rows)-len(hints)
    last=len(rows)-1
    start = original[:original.index("def lit0 :")]
    start = re.sub(r"/- Credit:.*?-/", """/-!
# A finite Erdős–Szekeres signotope case

Credit: @tharunekam. The geometric clauses and the semantic bridge follow the
W40 and W93 proofs. This certificate resolves the true/false case of the
16-point reduction by @paulogeyer (upstream PR 168678). Its numeric data
are a reverse unit propagation refutation checked by the Lean kernel.
-/""", start, count=1, flags=re.S)
    literals = min((tiered("lit",rows,a,b,g) for a,b,g in [(5,6,256),(4,5,128),(4,6,512),(5,6,512)]),key=len)
    reasons = min((tiered("reason",hints,a,b,g) for a,b,g in [(7,8,256),(6,7,256),(7,8,512),(7,9,512)]),key=len)
    checker = original[original.index("def db (i : Nat)"):original.index("set_option maxRecDepth 100000 in")]
    checker = checker.replace("i - 4908",f"i - {n}")
    calculations,combined = shards(n,last+1,24,False)
    unsat = f"""theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {n} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {combined} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof
"""
    geom = original[original.index("namespace W93Geom"):original.index("set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source0")]
    geom = re.sub(r"def physical : Array Nat := #\[[^\n]+\]\n",array("physical",physical),geom)
    geom = geom.replace("((7,9,10),true)","((7,9,10),false)")
    check(geom.count("((10,11,12),false)") == 1, "incorrect anchor source")
    geom = geom.replace("((10,11,12),false)","((10,11,12),true)")
    geom = geom.replace(" <;> simp_all <;> omega\n"," <;> simp_all\n")
    source,combined = shards(0,n,64,True)
    finish = f"""theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({combined} i (Nat.zero_le i) hi)
end W93Geom
"""
    data = start+literals+reasons+checker+calculations+unsat+geom+source+finish
    data = data.replace("W93Geom","W241Geom").replace("W93Proof","W241Proof")
    data += (HERE/"SemanticToH2.lean.in").read_text()
    check(data.count("((7,9,10),false)") == 1, "incorrect geometry unit")
    check(data.count("theorem OMA.solution :") == 1 and '"' not in data, "bad submission format")
    return data, (len(physical),n,len(hints),sum(map(len,hints)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference",type=Path)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("output",type=Path)
    opts = parser.parse_args()
    data,stats = assemble(opts.reference,opts.certificate)
    opts.output.write_bytes(data.encode())
    print(f"variables/initial/learned/hints: {stats}; {len(data.encode())} bytes; SHA256 {sha256(data.encode()).hexdigest()}")
