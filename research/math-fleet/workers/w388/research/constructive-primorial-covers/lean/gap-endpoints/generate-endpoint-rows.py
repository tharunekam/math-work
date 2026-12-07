"""Generate a Lean certificate that both endpoints avoid all divisors in [2,105533]."""
from pathlib import Path
import json
import math
import re
import sys

def balanced(parts, combine):
    if len(parts) == 1:
        return parts[0]
    middle = len(parts) // 2
    return combine(balanced(parts[:middle], combine), balanced(parts[middle:], combine))

anchor_file, out = map(Path, sys.argv[1:])
width, cutoff, span = 4096, 105533, 760696
anchor = int(re.search(r"0x([0-9a-f]+)", anchor_file.read_text()).group(1), 16)
least = list(range(cutoff+1))
for p in range(2, math.isqrt(cutoff)+1):
    if least[p] == p:
        for n in range(p*p, cutoff+1, p):
            if least[n] == n:
                least[n] = p
assert all(d % p == 0 and (anchor % p) and ((anchor+span) % p)
           for d, p in enumerate(least) if d >= 2)
out.mkdir(parents=True, exist_ok=True)
slices, manifest = [], []
for i, start in enumerate(range(2, cutoff+1, width)):
    end = min(start+width, cutoff+1)
    offset, length = start-1, end-start
    ps = sorted(set(least[start:end]))
    leaves = []
    cover = 0
    for p in ps:
        residue = (-offset) % p
        hits = (length-residue)//p+1
        assert hits > 0
        depth = (hits-1).bit_length()
        leaves.append(f"(.one {p} {residue} {depth})")
        for position in range(residue, length+1, p):
            cover |= 1 << position
    assert (cover >> 1) & ((1 << length)-1) == (1 << length)-1
    rows = balanced(leaves, lambda a,b:f"(.merge {a} {b})")
    module = f"EndpointRow{i:03d}"
    file = f"""import Bit10070Anchor
import EndpointSieve

namespace W388BitNumerical10070.{module}
open W388BitCover W388EndpointSieve

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def rows : Rows :=
  {rows}

theorem block : ∀ d, {start} ≤ d → d < {end} → (¬d ∣ anchor) ∧ ¬d ∣ (anchor + {span}) :=
  unit_block {offset} {length} anchor (anchor + {span}) rows (by decide +kernel) (by decide +kernel)

#print axioms block

end W388BitNumerical10070.{module}
"""
    (out/(module+".lean")).write_text(file)
    slices.append((module,start,end))
    manifest.append(dict(module=module,lo=start,hi=end,count=len(ps)))
imports = "\n".join("import "+m for m,_,_ in slices)
proof = balanced([(f"{m}.block",a,b) for m,a,b in slices],
    lambda l,r:(f"(W388EndpointSieve.join (start := {l[1]}) (mid := {l[2]}) (finish := {r[2]}) {l[0]} {r[0]})", l[1],r[2]) if l[2]==r[1] else None)
assert proof[1:] == (2,cutoff+1)
file = f"""{imports}

namespace W388BitNumerical10070

private theorem bothEndpoints : ∀ d, 2 ≤ d → d < {cutoff+1} → (¬d ∣ anchor) ∧ ¬d ∣ (anchor + {span}) :=
  {proof[0]}

theorem endpointLeft : ∀ d, 2 ≤ d → d ≤ {cutoff} → ¬d ∣ anchor := by
  intro d lo hi
  exact (bothEndpoints d lo (by omega)).1

theorem endpointRight : ∀ d, 2 ≤ d → d ≤ {cutoff} → ¬d ∣ (anchor + {span}) := by
  intro d lo hi
  exact (bothEndpoints d lo (by omega)).2

#print axioms endpointLeft
#print axioms endpointRight

end W388BitNumerical10070
"""
(out/"EndpointPair.lean").write_text(file)
(out/"endpoint-blocks.json").write_text(json.dumps(manifest,indent=2)+"\n")
print(len(slices),sum(x["count"] for x in manifest),sum((out/(m+".lean")).stat().st_size for m,_,_ in slices))
