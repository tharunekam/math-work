"""Convert the original packet pages to big-endian and decode fields by shifts."""
import argparse
from hashlib import sha256
from pathlib import Path
import re

ORIGINAL = "ee798cc234ec461bfe616ca862c34eaa2f72d8f18671c373562e0c6093d3e89e"
PAGE = re.compile(r"(?m)(^private def page \([^)]*\) : Nat :=\n)([^\n]+)")
HEX = re.compile(r"0x[\da-f]+")
NATURAL = """def Packet.natural (p : Packet) (tree offset : Nat) : Nat × Nat :=
  let (width, next) := p.symbol tree 32 offset 0
  (2^width + p.window next width - 1, next + width)

"""


def page_literal(match):
    data = int(match[0], 16).to_bytes(512, "little")
    significant = data.rstrip(b"\x00")
    if not significant:
        return "0"
    value = hex(int.from_bytes(significant, "big"))
    padding = (512 - len(significant)) * 8
    return f"({value} <<< {padding})" if padding else value


def convert(source):
    if sha256(source).hexdigest() != ORIGINAL:
        raise ValueError("unexpected original checker input")
    text = source.decode("utf-8")
    text, count = PAGE.subn(lambda m: m[1] + HEX.sub(page_literal, m[2]), text)
    if count != 19:
        raise ValueError(f"expected 19 packet tables, found {count}")
    start, stop = text.index("def Packet.byte "), text.index("def Packet.symbol ")
    definitions = Path(__file__).with_name("PageWindow.lean.inc").read_text(encoding="utf-8")
    text = text[:start] + definitions + text[stop:]
    start, stop = text.index("def Packet.takeBits "), text.index("def Packet.codes ")
    return (text[:start] + NATURAL + text[stop:]).encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = convert(args.source.read_bytes())
    if len(data) > 524288:
        raise ValueError("result exceeds the upstream size limit")
    args.output.write_bytes(data)
    print(len(data), sha256(data).hexdigest())
