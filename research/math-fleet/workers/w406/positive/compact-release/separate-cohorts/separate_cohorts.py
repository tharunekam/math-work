"""Name each bounded kernel check separately and share identical packet pages.

The input is the original under-cap, lexically corrected whole W406 source.
The resulting 171 positive/zero cohort applications have the same states,
policy cursors and cut arguments. Only the names and declaration placement
change. The two first-page words of the 47 stream each occur twice in the
original source; reuse the original small packet to pay for those names.
"""
import argparse
from hashlib import sha1, sha256
from pathlib import Path
import re

INPUT = "91af555f12354e6797dc7145df192b7b32063546"
BRANCH = "namespace MathFleet.W114.ZeroThree.Branch61Compact"
STREAM = "namespace MathFleet.W114.Branch47Data"
FIRST = "namespace MathFleet.W406.SplitFirstCut"


def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def flat_cohorts(source):
    start = source.index("private def cut21 :=", source.index(BRANCH))
    end = source.index("private def cut167 :=", start)
    original = source[start:end]
    headers = list(re.finditer(r"private def (cut\d+) :=", original))
    declarations = []
    known = set()
    for i, match in enumerate(headers):
        stop = headers[i + 1].start() if i + 1 < len(headers) else len(original)
        body = original[match.end():stop].strip()
        tokens = re.findall(r"packedCut|cut\d+|0x[\da-f]+|\d+|[\[\],]", body)
        if "".join(tokens) != "".join(body.split()):
            raise ValueError("Unexpected token in " + match[1])
        index = 0

        def take(expected):
            nonlocal index
            assert tokens[index] == expected, (match[1], index, expected)
            index += 1

        def subtree(name=None):
            nonlocal index
            first = tokens[index]
            index += 1
            if re.fullmatch(r"cut\d+", first):
                assert first in known
                return first
            assert first == "packedCut"
            state, cursor = tokens[index:index+2]
            index += 2
            take("[")
            children = []
            while tokens[index] != "]":
                if children:
                    take(",")
                children.append(subtree())
            take("]")
            if name is None:
                name = "p" + str(len(declarations))
            assert name not in known
            known.add(name)
            declarations.append(f"private def {name} := cut {state} {cursor} [{','.join(children)}]")
            return name

        subtree(match[1])
        assert index == len(tokens)
    assert len(declarations) == 167 and len(headers) == 18
    updated = source[:start] + "\n".join(declarations) + "\n" + source[end:]
    return updated.replace("private abbrev packedCut (code", "private abbrev cut (code", 1)


def share_pages(source):
    start = source.index("private def packet : Packet :=", source.index(FIRST))
    stop = source.index("/--", start)
    prefix = source[start:stop].strip()
    small = re.search(r"⟨\.word (0x[0-9a-f]+),\s*\.word (0x[0-9a-f]+),\s*([\s\S]+)⟩$", prefix)
    assert small is not None
    full_start = source.index(STREAM)
    full_end = source.index("end MathFleet.W114.Branch47Data", full_start)
    original = source[full_start:full_end]
    assert "".join(small[3].split()) in "".join(original.split())
    full = original.replace("def packet : Packet :=",
                            prefix.replace("private def packet :", "def firstPage :") +
                            "\n\ndef packet : Packet :=", 1)
    for word, field in zip(small.groups()[:2], ("cut", "sparse")):
        literal = "(W " + word + ")"
        assert full.count(literal) == 1 and len(word) == 1026
        full = full.replace(literal, "firstPage." + field, 1)
    tail = full.index(",46351,", full.index("def packet : Packet"))
    assert "".join(full[tail+1:].split()) == "".join(small[3].split()) + "⟩"
    full = full[:tail] + ",firstPage.sparseBytes,firstPage.tagBook⟩\n\n"
    source = source[:start] + "private abbrev packet := MathFleet.W114.Branch47Data.firstPage\n\n" + source[stop:]
    return source.replace(original, full, 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    old = args.input.read_bytes()
    assert git_blob(old) == INPUT
    new = share_pages(flat_cohorts(old.decode("utf-8"))).encode("utf-8")
    assert len(new) == 524054 and len(new) <= 512 * 1024
    args.output.write_bytes(new)
    print(len(new), git_blob(new), sha256(new).hexdigest())


if __name__ == "__main__":
    main()
