"""Encode antecedent-ID gaps by magnitude and a context-sensitive prefix code."""
import argparse
from collections import Counter
from pathlib import Path
import re
import os
import runpy

alternatives = Path(__file__).resolve().parents[2]
exact_tools = Path(os.environ.get("W140_EXACT_TOOLS", alternatives / "pure-resolution" / "reproduce"))
block_tools = Path(os.environ.get("W140_BLOCK_TOOLS", alternatives / "resolution-blocks" / "reproduce"))
exact = runpy.run_path(str(exact_tools / "encode.py"))
rice = runpy.run_path(str(exact_tools / "validate.py"))
prefix = runpy.run_path(str(block_tools / "fast_prefix.py"))


def shape(gap):
    value = gap + 1
    exponent = value.bit_length() - 1
    residual_bits = max(0, exponent - 2)
    symbol = 4 * exponent + ((value - (1 << exponent)) >> residual_bits)
    return symbol, residual_bits, value % (1 << residual_bits)


def transform(text):
    words = rice["numerical_pages"](text, "setUnions")
    group = int(re.search(r"let g := i / (\d+)", text)[1])
    base = int(re.search(r"if j < (\d+) then \[\] else", text)[1])
    distribution = [Counter(), Counter()]
    groups = []
    for k, word in enumerate(words):
        cutoff = base + group * k - 128
        start = 0
        items = []
        for j in rice["union"](word):
            ctx = int(start >= cutoff)
            symbol, bits, residual = shape(j - start)
            items.append((ctx, symbol, bits, residual))
            distribution[ctx][symbol] += 1
            start = j + 1
        groups.append(items)

    codes = []
    books = []
    primary = []
    for counts in distribution:
        code, book = exact["huffman"](counts)
        codes.append(code)
        books.append(book)
        for p in range(128):
            short = [(v, n) for v, (s, n) in code.items()
                     if n <= 7 and p % (1 << n) == s]
            if len(short) > 1:
                raise ValueError("ambiguous prefix")
            primary.append(16 * short[0][0] + short[0][1] if short else 0)
    new_words = []
    for row in groups:
        value = 1
        for ctx, symbol, bits, residual in reversed(row):
            code, size = codes[ctx][symbol]
            value = (((value << bits) + residual) << size) + code
        new_words.append(value)
    start = text.index("def setUnions0 :")
    end = text.index("def memberships0 :", start)
    text = text[:start] + exact["table"]("setUnions", new_words) + text[end:]
    start = text.index("def readUnion ")
    end = text.index("def prefixFirst :", start)
    depth = max(n for code in codes for _, n in code.values()) + 1
    decoder = prefix["emit_packed_array"]("gapPrimary", primary)
    decoder += f"""def gapFar : Nat := {hex(books[0])}
def gapNear : Nat := {hex(books[1])}

def gapSlow (book : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, x => (0,x)
  | k+1, pos, x =>
    let v := (book >>> (10*pos)) % 1024
    if 512 ≤ v then (v-512, x) else
      gapSlow book k (pos+1+(if x%2=1 then v else 0)) (x >>> 1)

def gapDigit (recent : Bool) (x : Nat) : Nat × Nat :=
  let v := gapPrimaryAt ((if recent then 128 else 0) + x % 128)
  if v = 0 then gapSlow (if recent then gapNear else gapFar) {depth} 0 x
  else (v >>> 4, x >>> (v % 16))

def readUnion (cutoff : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, x, start =>
    if x ≤ 1 then [] else
      let (symbol, rest) := gapDigit (decide (cutoff ≤ start)) x
      let level := symbol / 4
      let bits := level - 2
      let j := start + ((1 <<< level) + ((symbol % 4) <<< bits) + rest % (1 <<< bits) - 1)
      j :: readUnion cutoff k (rest >>> bits) (j+1)

"""
    text = text[:start] + decoder + text[end:]
    pattern = r"readUnion \(word % 16\) (\d+) \(word >>> 4\) 0"
    text, changes = re.subn(pattern, rf"readUnion ({base} + {group}*g - 128) \1 word 0", text)
    if changes != 1:
        raise ValueError("unexpected input decoder interface")
    return text

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    args.output.write_text(transform(args.source.read_text()))
    print(args.output.stat().st_size)
