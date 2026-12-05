"""Select the measured W140 resolution pivot using native modulus and shift operations."""
from argparse import ArgumentParser
from pathlib import Path

def index_modulus(coordinates):
    for candidate in range(coordinates + 1, 4 * coordinates + 1):
        if len({pow(2, i, candidate) for i in range(coordinates)}) == coordinates:
            return candidate
    raise ValueError("no collision-free coordinate modulus in the search interval")

def replace(source, coordinates=577):
    if not 1 <= coordinates <= 1024:
        raise ValueError("the ten-bit packed index supports 1 to 1024 coordinates")
    prime = index_modulus(coordinates)
    slots = [0] * prime
    residues = set()
    for i in range(coordinates):
        r = pow(2, i, prime)
        if r in residues:
            raise ValueError("the index residue repeats")
        residues.add(r)
        slots[r] = i
    frames = [sum(k << (10 * j) for j, k in enumerate(slots[offset:offset + 16]))
              for offset in range(0, len(slots), 16)]
    values = ",".join(hex(v) for v in frames)
    helper = f"""\
/- The residue table proposes an index. The resolution soundness lemma applies to every index. -/
def pivotFrames : Array Nat := #[{values}]

def pivotIndex (mask : Nat) : Nat :=
  let residue := mask % {prime}
  (pivotFrames.getD (residue / 16) 0 >>> (10 * (residue % 16))) % 1024

"""
    start = source.index("def resolve (a b : Clause)")
    end = source.index("def encode", start) if "def encode" in source[start:] else source.index("def collect", start)
    zone = source[start:end]
    if zone.count("Nat.log2") != 4:
        raise ValueError("W134 resolution definition and proof changed")
    new = source[:start] + helper + zone.replace("Nat.log2","pivotIndex") + source[end:]
    rotate = "(previous - (previous &&& (previous-1))).log2"
    if new.count(rotate) > 1:
        raise ValueError("membership rotation has changed")
    trailing = sum(((v & -v).bit_length() - 1 if v else 0) << (4*v) for v in range(256))
    return new.replace(rotate, f"(({hex(trailing)} : Nat) >>> (4 * previous)) % 16")

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--coordinates",type=int,default=577)
    args = parser.parse_args()
    args.output.write_text(replace(args.source.read_text(), args.coordinates))
