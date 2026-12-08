"""Build the exact one-file width-36 proof from the ten trees."""
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = "oeis-a325480.R1.H3.R2.H3.R1.H2"
SOURCE = "OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1"
# Low-endian prefix codes as (value, length).
CODE = {1: (0, 1), 3: (1, 2), 2: (3, 3), 0: (7, 4), 4: (15, 5), 5: (31, 5)}
DECODER = """
/-- Each low-endian prefix selects a pivot or requests expansion.
    The most frequent pivot occupies one bit. -/
def choice (c : Nat) : Nat :=
  if c % 2 = 0 then 1 else if c % 4 = 1 then 3 else if c % 8 = 3 then 2
  else if c % 16 = 7 then 0 else if c % 32 = 15 then 4 else 5

def advance (c : Nat) : Nat :=
  if c % 2 = 0 then c / 2 else if c % 4 = 1 then c / 4
  else if c % 8 = 3 then c / 8 else if c % 16 = 7 then c / 16 else c / 32
"""

def pack(records):
    bits = 0
    out = 0
    for digits in records:
        for d in digits:
            value, width = CODE[d]
            out |= value << bits
            bits += width
    return hex(out), bits


def cov_tree(names):
    if len(names) == 1:
        return "(Cov.of " + names[0] + ")"
    m = len(names) // 2
    return "(" + cov_tree(names[:m]) + ".app " + cov_tree(names[m:]) + ")"


def assemble():
    cache = ROOT.parent / "audit-next-readonly" / "a325480-lean.gz"
    previous = json.load(gzip.open(cache, "rt"))["proof"]
    core = previous[previous.index("namespace A325480Modular"):previous.index("theorem seed_zero")]
    assert core.count("c % 16") == 4 and core.count("c / 16") == 3
    core = core.replace("c % 16", "choice c").replace("c / 16", "advance c")
    core = core.replace("def chkNode", DECODER + "\ndef chkNode")
    out = [f"import {SOURCE}\n", """-- Width-36 owner seeds 25 through 34.
-- The modular sieve is by @parton69. The coverage and dead-pivot soundness
-- argument adapts @adammcarter's accepted width-22 proof. The compressed
-- pivot trees below were computed for this exact range.
""", core, """
theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide

def C36 (i lo hi c : Nat) : Bool :=
  chkRange 36 23 [11,13,5,7,17,19,29,31] i lo hi c

end Cert
end A325480Modular

open A325480Modular.Cert
open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

"""]
    seen = {}
    for line in gzip.open(ROOT / "certificates.tsv.gz", "rt"):
        i, j, length, h = line.split()
        i, j, length = map(int, (i, j, length))
        assert (i, j) not in seen
        seen[i,j] = [int(d, 16) for d in h.zfill(length)[::-1]] if length else []
        assert len(seen[i,j]) == length
    assert set(seen) == {(i,j) for i in range(25,35) for j in range(71)}
    groups = []
    total_bits = 0
    for i in range(25,35):
        names = []
        lo = 0
        while lo < 71:
            hi, count = lo, 0
            while hi < 71 and (hi == lo or count + len(seen[i,hi]) <= 1800):
                count += len(seen[i,hi])
                hi += 1
            h, bits = pack(seen[i,j] for j in range(lo,hi))
            total_bits += bits
            name = f"owner_{i}_{lo}"
            out.append(f"set_option maxHeartbeats 0 in\nprivate theorem {name} : C36 {i} {lo} {hi} {h} = true := by decide +kernel")
            names.append(name)
            groups.append(dict(i=i,lo=lo,hi=hi,digits=count,bits=bits))
            lo = hi
        out.append(f"private theorem ownerSeed_{i} : A325480Modular.checkOwnerSeed 36 {i} = true :=\n  Cov.seed r36 {cov_tree(names)}\n")
    out.append("theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by\n  intro i upper lower\n  interval_cases i\n  exacts ["+", ".join(f"ownerSeed_{i}" for i in range(25,35))+"]")
    data = ("\n".join(out)+"\n").encode()
    assert len(data) < 524288
    output = ROOT / "submission" / "proofs" / (TARGET+".lean")
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_bytes(data)
    (ROOT/"groups.json").write_text(json.dumps(groups,separators=(",",":"))+"\n")
    print(len(groups),total_bits,len(data),hashlib.sha256(data).hexdigest())

if __name__ == "__main__":
    assemble()
