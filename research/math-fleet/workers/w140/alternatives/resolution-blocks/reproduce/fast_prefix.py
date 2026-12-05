"""Replace a packed binary Huffman tree with an equivalent two-level Lean decoder."""
import argparse
import json
from pathlib import Path
import re


def codes_in_tree(book):
    """Read the original low-bit-first code words from the preorder tree."""
    codes = {}

    def walk(node, word, width):
        value = (book >> (10 * node)) % 1024
        if value >= 512:
            if not 0 < width < 16:
                raise ValueError("certificate requires code lengths between 1 and 15")
            symbol = value - 512
            if symbol in codes:
                raise ValueError("repeated symbol in Huffman tree")
            codes[symbol] = (word, width)
        else:
            if value == 0 or width >= 15:
                raise ValueError("invalid Huffman subtree")
            walk(node + 1, word, width + 1)
            walk(node + 1 + value, word + (1 << width), width + 1)

    walk(0, 0, 0)
    return codes


def make_tables(codes, width):
    """Each direct entry packs (symbol, consumed bits); zero length points to a suffix page."""
    if not 1 <= width <= 14:
        raise ValueError("prefix width must be between 1 and 14")
    primary = []
    suffix = []
    for prefix in range(1 << width):
        short = [(symbol, n) for symbol, (word, n) in codes.items()
                 if n <= width and prefix % (1 << n) == word]
        if short:
            if len(short) != 1:
                raise ValueError("ambiguous short code")
            symbol, n = short[0]
            primary.append((symbol << 4) + n)
            continue
        longer = [(symbol, word >> width, n - width)
                  for symbol, (word, n) in codes.items()
                  if n > width and word % (1 << width) == prefix]
        depth = max((n for _, _, n in longer), default=0)
        if not 1 <= depth <= 8:
            raise ValueError("prefix has no suffix page or needs more than eight suffix bits")
        primary.append(((len(suffix) << 3) + depth - 1) << 4)
        for bits in range(1 << depth):
            matches = [(symbol, n) for symbol, word, n in longer
                       if bits % (1 << n) == word]
            if len(matches) != 1:
                raise ValueError("invalid suffix code")
            symbol, n = matches[0]
            suffix.append((symbol << 4) + n + width)
    return primary, suffix


def emit_packed_array(name, entries):
    bits = max(entries).bit_length()
    page = 16
    words = [sum(value << (bits * j) for j, value in enumerate(entries[k:k + page]))
             for k in range(0, len(entries), page)]
    values = ",".join(map(hex, words))
    return (f"def {name} : Array Nat := #[{values}]\n"
            f"def {name}At (i : Nat) := ({name}.getD (i / {page}) 0 >>> "
            f"({bits} * (i % {page}))) % {1 << bits}\n")


def replace(source, width):
    tree = re.search(r"^def maskBook : Nat := (\S+)$", source, re.M)
    if tree is None:
        raise ValueError("source lacks the expected binary Huffman tree")
    first, tail = make_tables(codes_in_tree(int(tree[1], 0)), width)
    decoder = emit_packed_array("prefixFirst", first) + emit_packed_array("prefixTail", tail)
    decoder += f"""
def membershipDigit (x : Nat) : Nat × Nat :=
  let first := prefixFirstAt (x % {1 << width})
  let info := first >>> 4
  let entry := if first % 16 = 0 then
    prefixTailAt ((info >>> 3) + ((x >>> {width}) % (1 <<< (info % 8 + 1))))
    else first
  (entry >>> 4, x >>> (entry % 16))
"""
    end = source.index("def exactParents ", tree.start())
    new = source[:tree.start()] + decoder + "\n" + source[end:]
    new, matches = re.subn(r"membershipDigit \d+ 0 x", "membershipDigit x", new)
    if matches != 1:
        raise ValueError("expected exactly one call to the original decoder")
    return new, {
        "width": width, "short_table": len(first), "secondary_table": len(tail),
        "encoded_table_bytes": len(decoder.encode()), "source_delta": len(new.encode()) - len(source.encode())
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--width", type=int, default=8)
    args = parser.parse_args()
    text, report = replace(args.source.read_text(), args.width)
    args.output.write_text(text)
    print(json.dumps(report, indent=2))
