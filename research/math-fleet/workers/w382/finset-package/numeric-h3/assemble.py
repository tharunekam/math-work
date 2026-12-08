"""Rebuild the arithmetic H3 witness from the pinned 23-point certificate.

Usage: python3 -I assemble.py path/to/portable-h3/source.lean output.lean
Each original six-bit stream becomes a natural number. Both prefix trees and
every original digit are checked independently after constructing those numbers.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

source_path, output_path = map(Path, sys.argv[1:])
source = source_path.read_text(encoding="utf-8")
assert sha256(source.encode()).hexdigest() == "865b1621ead27f25c8be70e2974ca2d41436668868375d30f50013f1ae33fbb2"
digits = dict(zip("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_", range(64)))


def numerical_stream(match):
    old = match[1]
    value = 0
    for digit in reversed(old):
        value = 64 * value + digits[digit]
    assert all(((value >> (6 * i)) & 63) == digits[digit] for i, digit in enumerate(old))
    return hex(value)


def numerical_tree(match):
    """Serialize the full old tree in preorder, then independently decode it."""
    name, expression = match.groups()
    tokens = iter(re.findall(r"\.fork|\.value|\d+", expression))
    width = max(map(int, re.findall(r"\.value (\d+)", expression))).bit_length()
    preorder = []

    def parse():
        if next(tokens) == ".value":
            label = int(next(tokens))
            preorder.append(1 + 2 * label)
            return label, 1
        preorder.append(0)
        left, left_depth = parse()
        right, right_depth = parse()
        return (left, right), 1 + max(left_depth, right_depth)

    expected, depth = parse()
    assert list(tokens) == []
    bits = 0
    for token in reversed(preorder):
        bits = ((bits << (width + 1)) | token) if token else bits << 1

    def read(remaining, bits):
        assert remaining > 0
        if bits % 2:
            return (bits >> 1) % (1 << width), bits >> (width + 1)
        left, tail = read(remaining - 1, bits >> 1)
        right, tail = read(remaining - 1, tail)
        return (left, right), tail

    assert read(depth, bits) == (expected, 0)
    return f"private def {name} : Prefix := (readPrefix {width} {depth} {hex(bits)}).1"


source, count = re.subn(r'\((?:Portable23\.)?bitStream "([A-Za-z0-9_-]+)"\)', numerical_stream, source)
assert count == 456
source = source[:source.index("def base64Digit")] + source[source.index("def variable :"):]

# The shelf already verifies every leaf. The original second flat catalogue
# and its cardinality theorem do not occur in the registered proof.
source = source[:source.index("private def part0")] + source[source.index("end FourTermInterval.Portable23"):]
limits = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n"
row_check = r"theorem checked\d{3} : Family rows\d{3} := family_of_check \(by decide \+kernel\)\n"
source, count = re.subn(re.escape(limits) + row_check, "", source)
assert count == 121
old_proof = next(line for line in source.splitlines() if line.startswith("private theorem shelf_ok"))
shelf_proof = """private theorem shelf_ok : SafeShelf verifiedShelf := by
  repeat' apply And.intro
  all_goals apply family_of_check
  all_goals decide +kernel"""
source = source.replace(old_proof, limits + shelf_proof)

# Keep every original kernel decision. Group entries in the five lists so
# size is spent on mathematical data, avoiding repeated option declarations.
for family in ["even12", "even13", "even14", "odd12", "odd13"]:
    start = source.index(limits + "private def " + family + "Batch000")
    stop = source.index(limits + "private theorem " + family + "Complete", start)
    segment = source[start:stop]
    header = next(line for line in segment.splitlines() if line.startswith("private def " + family + "Packets"))
    entries = re.findall(r"\n  (packet \(unpackProfiles [^\n]+)", segment)
    assert entries and len(entries) == segment.count("Batch") // 2
    source = source[:start] + limits + header + "\n  " + ",\n  ".join(entries) + "]\n" + source[stop:]

block = """private def checkedBlock {p t : Nat} (length prior bits : Nat)
    (pass : (unpackProfiles p length prior bits).all (Profile.accepts p t) = true) : Checked p t :=
  packet (unpackProfiles p length prior bits) pass

"""
source = source.replace("def collectPackets", block + "def collectPackets", 1)
source, count = re.subn(
    r"packet \(unpackProfiles [01] (\d+ \d+ 0x[0-9a-f]+)\) \(by decide \+kernel\)",
    r"checkedBlock \1 (by decide +kernel)", source)
assert count == 335
reader = """ /-- Read the preorder listing of a finite binary prefix tree with fixed-width leaf labels. -/
private def readPrefix (width : Nat) : Nat → Nat → Prefix × Nat
  | 0, s => (.value 0, s)
  | depth+1, s =>
    if s % 2 = 1 then (.value ((s >>> 1) % 2^width), s >>> (width+1))
    else
      let (left, tail) := readPrefix width depth (s >>> 1)
      let (right, tail) := readPrefix width depth tail
      (.fork left right, tail)

""".lstrip()
start = source.index("private def geometry : Prefix")
source = source[:start] + reader + re.sub(r"private def (geometry|weights) : Prefix := (.+)", numerical_tree, source[start:])

source = re.sub(r"\bvariable\b", "readVarint", source)
source = source.replace("by_cases f : i ∈ points r <;> simp [coefficient, e, f]",
                        "by_cases f : i ∈ points r <;> simp [coefficient, f]")
source = source.replace("obtain ⟨size, checked⟩ := Bool.and_eq_true.mp h",
                        "obtain ⟨size, checked⟩ := Bool.and_eq_true_iff.mp h")
before = '  have both := count_append cut 0 45 45'
after = '''  have both : count cut 0 90 = count cut 0 45 + count cut 45 45 := count_append cut 0 45 45
  rw [left, right, size'] at both'''
assert source.count(before) == 1
source = source.replace(before, after)

assert len(source.encode()) <= 512 * 1024
output_path.write_text(source, encoding="utf-8", newline="\n")
