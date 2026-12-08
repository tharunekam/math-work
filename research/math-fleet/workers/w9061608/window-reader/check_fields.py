"""Replay each instruction of both actual Lean tables and compare every field."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

ORDER = re.compile(r"(?m)^namespace W402\.LongestPath\.Fixed\.P(\d\d)$")
PAGE = re.compile(r"(?m)^private def page [^\n]+\n([^\n]+)")
WORD = re.compile(r"(0x[\da-f]+)(?: <<< (\d+))?")


def parse(text):
    sections = ORDER.split(text)
    orders = {}
    for index in range(1, len(sections), 2):
        order, source = int(sections[index]), sections[index + 1]
        expression = PAGE.search(source).group(1)
        pages = [int(v, 16) << int(shift or 0) for v, shift in WORD.findall(expression)]
        trees = [int(v, 16) for v in re.search(r"⟨page, ([^⟩]+)⟩", source)[1].split(", ")]
        assert len(trees) == 5 and pages
        orders[order] = (pages, trees)
    return orders


class Stream:
    def __init__(self, pages, new):
        self.pages = pages
        self.new = new
        self.offset = 0
        self.payload_bits = self.fields = self.crossings = 0

    def page(self, i):
        return self.pages[min(i, len(self.pages) - 1)]

    def bit(self):
        at = self.offset
        self.offset += 1
        if self.new:
            return (self.page(at // 4096) >> (4095 - at % 4096)) & 1
        byte = (self.page(at // 4096) >> (8 * ((at // 8) % 512))) % 256
        return (byte >> (7 - at % 8)) & 1

    def symbol(self, tree):
        node = 0
        for _ in range(32):
            branch = (tree >> (8 * (2 * node + self.bit()))) & 255
            if branch < 128:
                return branch
            node = branch - 128
        return 0

    def natural(self, tree):
        width = self.symbol(tree)
        self.fields += 1
        self.payload_bits += width
        if not self.new:
            value = 1
            for _ in range(width):
                value = 2 * value + self.bit()
            return value - 1
        index, offset = divmod(self.offset, 4096)
        remaining = 4096 - offset
        if width <= remaining:
            val = (self.page(index) >> (remaining - width)) % (1 << width)
        else:
            self.crossings += 1
            tail = width - remaining
            val = ((self.page(index) % (1 << remaining)) << tail) + (self.page(index + 1) >> (4096 - tail))
        self.offset += width
        return (1 << width) + val - 1

    def step(self, trees):
        op, old, image, path, keep = trees
        code = self.symbol(op)
        if code == 23:
            return ("copy", self.natural(old), self.natural(image))
        slot = self.natural(keep)
        if code >= 75:
            return ("pivot", slot, code - 75, (0,))
        if code >= 50:
            count = self.natural(path)
            return ("pivot", slot, code - 50, tuple(self.natural(path) for _ in range(count)))
        if code >= 26:
            return ("pivot", slot, code - 26, (self.natural(path),))
        return ("pivot", slot, max(0, code - 2), ())


def replay(original, alternative, profiles):
    old, new = parse(original.read_text()), parse(alternative.read_text())
    assert set(old) == set(new) == set(range(3, 22))
    result = []
    for row in profiles:
        order = row["order"]
        a, t = old[order]
        b, u = new[order]
        assert t == u and len(a) == len(b)
        # Check the endian change for every physical bit, including the zero-padded last page.
        assert all(x.to_bytes(512, "little") == y.to_bytes(512, "big") for x, y in zip(a, b))
        before, after = Stream(a, False), Stream(b, True)
        for node in range(row["nodes"]):
            x, y = before.step(t), after.step(u)
            assert x == y and before.offset == after.offset, (order, node, x, y)
        result.append(dict(order=order, nodes=row["nodes"], pages=len(a), bits_consumed=after.offset,
                           natural_fields=after.fields, scalar_payload_bit_reads=after.payload_bits,
                           fields_crossing_a_page=after.crossings))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("original", "alternative", "profiles", "receipt"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rows = replay(args.original, args.alternative, json.loads(args.profiles.read_bytes()))
    totals = {k: sum(r[k] for r in rows) for k in rows[0] if k != "order"}
    receipt = {"original_sha256": sha256(args.original.read_bytes()).hexdigest(),
               "alternative_sha256": sha256(args.alternative.read_bytes()).hexdigest(),
               "profiles_sha256": sha256(args.profiles.read_bytes()).hexdigest(),
               "totals": totals, "orders": rows}
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(totals)
