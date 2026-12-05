"""Pack W114's verified finite factor hints and Bloom data into balanced natural-number lookups."""
import argparse
import hashlib
from pathlib import Path
import re

FACTOR_BOUND = 251
FIELD_BITS = 13
FACTOR_STRIDE = 16
BLOOM_STRIDE = 32
BLOOM_WORD_BITS = 128


def numbers(source, name):
    match = re.search(r"private def " + name + r" : Array ℕ := #\[(.*?)\]", source, re.S)
    if match is None:
        raise ValueError("Missing original array " + name)
    return [int(v, 16) for v in re.findall(r"0x[0-9a-fA-F]+", match.group(1))]


def factor_block(values):
    offsets = 0
    data = 0
    offset = 0
    for i, value in enumerate(values + [1] * (FACTOR_STRIDE - len(values))):
        offsets |= offset << (FIELD_BITS * i)
        data |= value << offset
        offset += max(1, value.bit_length())
    if offset >= 1 << FIELD_BITS:
        raise ValueError("The packed offsets exceed their field")
    offsets |= offset << (FIELD_BITS * FACTOR_STRIDE)
    return offsets | (data << (FIELD_BITS * (FACTOR_STRIDE + 1)))


def blocks(values, stride, pack):
    return [pack(values[i : i + stride]) for i in range(0, len(values), stride)]


def decision(values, lo, hi, indent):
    if hi - lo == 1:
        return hex(values[lo])
    mid = (lo + hi) // 2
    above = " " * indent
    return (f"if i < {mid} then\n{above}  {decision(values, lo, mid, indent + 2)}\n"
            f"{above}else\n{above}  {decision(values, mid, hi, indent + 2)}")


def pack_classifier(source):
    factors = numbers(source, "w47FactorBins")
    blooms = [numbers(source, name) for name in ["w47BloomA", "w47BloomB"]]
    if len(factors) != FACTOR_BOUND or [len(b) for b in blooms] != [255, 254]:
        raise ValueError("Source table bounds changed")
    groups = blocks(factors, FACTOR_STRIDE, factor_block)
    bloom_groups = [blocks(words, BLOOM_STRIDE, lambda span: sum(
        x << (BLOOM_WORD_BITS * i) for i, x in enumerate(span))) for words in blooms]
    for i, value in enumerate(factors):
        group = groups[i // 16]
        bounds = (group >> (13 * (i % 16))) % (1 << 26)
        lo, hi = bounds % 8192, bounds // 8192
        if ((group >> (221 + lo)) % (1 << (hi - lo))) != value:
            raise AssertionError(f"Incorrect decoded factor {i}")
    for words, packed in zip(blooms, bloom_groups):
        for i, w in enumerate(words):
            if (packed[i // 32] >> (128 * (i % 32))) % (1 << 128) != w:
                raise AssertionError(f"Incorrect decoded Bloom word {i}")
    intro = """/- Each group holds sixteen variable-width natural numbers. The low 221 bits
contain seventeen 13-bit offsets. Bloom bits use 4096-bit groups. -/
"""
    definitions = []
    for name, data in zip(["w47FactorGroup", "w47BloomA", "w47BloomB"], [groups, *bloom_groups]):
        definitions.append(f"private def {name} (i : ℕ) : ℕ :=\n  {decision(data, 0, len(data), 2)}\n")
    tail = """private def w47Factor (i : ℕ) : ℕ :=
  let g := w47FactorGroup (i/16)
  let bounds := Nat.land (Nat.shiftRight g (13*(i%16))) 67108863
  let lo := bounds%8192
  let width := bounds/8192-lo
  (Nat.shiftRight g (221+lo)) % (Nat.shiftLeft 1 width)

private def w47Gcd (q : ℕ) : ℕ :=
  Nat.gcd q (Nat.mul PRIM (w47Factor (q%251)))

private def w47Bit (table : ℕ → ℕ) (modulus q : ℕ) : Bool :=
  let i := q%modulus
  Nat.beq ((Nat.shiftRight (table (i/4096)) (i%4096))%2) 1

"""
    first = source.index("private def w47FactorBins")
    after = source.index("private def w47Residual", first)
    return source[:first] + intro + "\n".join(definitions) + "\n" + tail + source[after:]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    original = args.source.read_bytes()
    packed = pack_classifier(original.decode()).encode()
    args.output.write_bytes(packed)
    print(f"251 factor values and 509 Bloom words reproduced exactly; "
          f"byte delta {len(packed)-len(original)}; "
          f"SHA256 {hashlib.sha256(packed).hexdigest()}")
