"""Produce the proof and a focused computational pilot from the reviewed source."""
from ast import literal_eval
from dataclasses import dataclass
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
FILE = "oeis-a242879.R1.H1.lean"
ORIGINAL = ROOT.parent / "a242879-check" / "proofs" / FILE
EXPECTED = "02f40cccea7b3a9c4ba90966267c9e48437c5882356ae8c77550e65ca11901b7"
# The original list storage and the consumer proofs keep their own 150-element boundaries.
WIDTH = 15
ATTRIBUTION = "-- Certificate data and mathematical argument from upstream PR #148823.\n"
JOIN = """lemma joinChunks (f : ℕ → Bool) (a l r : ℕ)
    (hl : ∀ i < l, f (a + i) = true)
    (hr : ∀ i < r, f ((a + l) + i) = true) :
    ∀ i < l + r, f (a + i) = true := by
  intro i hi
  by_cases h : i < l
  · exact hl i h
  · have h' := hr (i - l) (by omega)
    rwa [show a + l + (i - l) = a + i by omega] at h'
"""

@dataclass(frozen=True)
class Block:
    kind: str
    group: int
    start: int
    size: int

    @property
    def name(self):
        return f"{self.kind}{self.group}"

    @property
    def predicate(self):
        return {"okc": "okIdx", "tk": "okN"}[self.kind]

    def leaves(self):
        return [Block(self.kind, self.group, self.start + j, min(WIDTH, self.size - j))
                for j in range(0, self.size, WIDTH)]

    def signature(self, name):
        return f"{name} : ∀ i < {self.size}, {self.predicate} ({self.start} + i) = true"

    def leaf_name(self):
        return f"{self.name}_from{self.start}"

    def leaf_text(self):
        return f"def {self.signature(self.leaf_name())} := by decide +kernel"

def assemble(leaves, indent):
    if len(leaves) == 1:
        return leaves[0].leaf_name()
    mid = len(leaves) // 2
    left, right = leaves[:mid], leaves[mid:]
    head = leaves[0]
    return ("(joinChunks " + f"{head.predicate} {head.start} "
            + f"{sum(b.size for b in left)} {sum(b.size for b in right)}\n"
            + indent + "  " + assemble(left, indent + "  ") + "\n"
            + indent + "  " + assemble(right, indent + "  ") + ")")

def aggregate(block, leaves):
    assert leaves[0].start == block.start
    assert leaves[-1].start + leaves[-1].size == block.start + block.size
    assert all(b.start + b.size == c.start for b,c in zip(leaves, leaves[1:]))
    return (f"theorem {block.signature(block.name)} :=\n  " + assemble(leaves, "  "))

def generator():
    original_bytes = ORIGINAL.read_bytes()
    assert sha256(original_bytes).hexdigest() == EXPECTED
    original = original_bytes.decode("utf-8")
    pattern = re.compile(
        r"^theorem (okc|tk)(\d+) : ∀ i < (\d+), (okIdx|okN) \((\d+) \+ i\) = true := by decide \+kernel$",
        re.M,
    )
    groups = []
    def repl(match):
        kind, group, size, pred, start = match.groups()
        block = Block(kind, int(group), int(start), int(size))
        assert block.predicate == pred
        groups.append(block)
        leaves = block.leaves()
        text = "\n\n".join([b.leaf_text() for b in leaves] + [aggregate(block, leaves)])
        return JOIN + "\n" + text if kind == "okc" and group == "0" else text
    full = pattern.sub(repl, original)
    assert len(groups) == 40
    full = full.replace("namespace A9F242879", ATTRIBUTION + "namespace A9F242879", 1)

    def data(prefix):
        return [e for _, seq in re.findall(rf"^def {prefix}(\d+) : List .*? := (\[.*\])$", original, re.M)
                for e in literal_eval(seq)]
    primes, entries = data("ch"), data("tc")
    assert len(primes) == 3001 and len(entries) == 2997

    # Estimate division work, independent of kernel implementation or wall clock.
    # pB visits all 166 d, but only calculates a remainder for d*d <= p.
    # cB stops at its first divisor. False candidates have already been excluded by pB.
    def prime_moduli(p):
        return isqrt(p) - 1

    def divisor_tests(m):
        return next(d - 1 for d in range(2,168) if m % d == 0 and d < m)

    def score(leaf):
        exposure = 0
        for i in range(leaf.start, leaf.start + leaf.size):
            if leaf.kind == "okc":
                a,b = primes[i:i+2]
                exposure += prime_moduli(a) + prime_moduli(b)
                exposure += sum(divisor_tests(m) for m in range(a+1,b))
            else:
                _,p,q = entries[i-4]
                exposure += prime_moduli(p) + prime_moduli(q) + 2
        return exposure

    top = [max((leaf for g in groups if g.kind == kind for leaf in g.leaves()), key=score)
           for kind in ("okc", "tk")]
    # The pilot has only the predicates, storage lists, and the two chosen proof-valued defs.
    pilot = full[:full.index("lemma pB_sound ")]
    pilot += full[full.index("def ch0 "):full.index("lemma joinChunks ")]
    pilot += full[full.index("def gchk "):full.index("lemma gchk_sound ")]
    pilot += full[full.index("def tc0 "):full.index("def tk0_from")]
    pilot += "\n\n".join(leaf.leaf_text() for leaf in top)
    pilot += "\n\nend A9F242879\n"

    (ROOT / "proofs").mkdir(exist_ok=True)
    outputs = {f"proofs/{FILE}": full, "A242HighestPilot.lean": pilot}
    for name, content in outputs.items():
        (ROOT / name).write_bytes(content.encode())
    metadata = {
        "upstream": {"pr": 148823, "author": "joaonevess", "sha256": EXPECTED},
        "certificate_leaf_width": WIDTH,
        "outputs": {name: {"sha256": sha256(content.encode()).hexdigest(), "bytes": len(content.encode())}
                    for name, content in outputs.items()},
        "groups": {kind: {"groups": len([g for g in groups if g.kind == kind]),
                          "leaves": len([b for g in groups if g.kind == kind for b in g.leaves()]),
                          "indices": sum(g.size for g in groups if g.kind == kind)}
                   for kind in ("okc", "tk")},
        "pilot": [{"name": b.leaf_name(), "first": b.start, "last": b.start + b.size - 1,
                   "estimated_remainder_operations": score(b)} for b in top],
        "lean_verification": "not performed by this generator",
    }
    (ROOT / "manifest.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return metadata

if __name__ == "__main__":
    print(json.dumps(generator(), indent=2))
