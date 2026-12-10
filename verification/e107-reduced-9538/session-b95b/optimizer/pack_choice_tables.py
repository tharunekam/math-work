"""Pack E107's untrusted Huffman lookup tables without changing word streams.

The resulting choices still feed the independently proved resolution checker.
This generator adds no Lean proof or assumption. Before rendering, Python
roundtrips every table entry and compares all 990 complete decoded choice lists.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

NAMESPACE = "OMA.E107ReachChoices"
TABLES = ("first", "after", "offset", "symbols", "lengths")
EXPECTED_COUNTS = {"first": 18, "after": 18, "offset": 18,
                   "symbols": 1708, "lengths": 990, "words": 990}


def extract(source: str) -> str:
    marker = "namespace " + NAMESPACE + "\n"
    assert source.count(marker) == 1, "Expected one original choices namespace"
    start = source.index(marker)
    stop = source.index("end " + NAMESPACE, start) + len("end " + NAMESPACE)
    return source[start:stop]


def pack(source: str) -> tuple[str, dict]:
    original = extract(source)
    block = original
    arrays: dict[str, list[int]] = {}
    packed: dict[str, tuple[int, int]] = {}
    metadata = []
    word_definition = ""
    for name in (*TABLES, "words"):
        pattern = rf"private def {name} : Array Nat := #\[(.*?)\]"
        match = re.search(pattern, original, re.S)
        assert match is not None, name
        values = [int(x.strip(), 0) for x in match[1].split(",") if x.strip()]
        assert len(values) == EXPECTED_COUNTS[name], name
        arrays[name] = values
        if name == "words":
            word_definition = match[0]
            continue
        width = max(values).bit_length()
        word = sum(value << (width * i) for i, value in enumerate(values))
        mask = (1 << width) - 1
        assert all(((word >> (width * i)) & mask) == value
                   for i, value in enumerate(values))
        assert all(((word >> (width * i)) & mask) == 0
                   for i in range(len(values), len(values) + 4))
        packed[name] = width, word
        replacement = (
            f"private def {name} (i : Nat) : Nat :=\n"
            f"  (0x{word:x} >>> ({width} * i)) &&& {mask}"
        )
        block = block.replace(match[0], replacement, 1)
        metadata.append({"name": name, "count": len(values), "width": width,
                         "original_bytes": len(match[0].encode()),
                         "packed_bytes": len(replacement.encode())})
    for name in ("first", "after", "offset"):
        needle = f"{name}[len]?.getD 0"
        assert block.count(needle) == 1, needle
        block = block.replace(needle, f"{name} len")
    needle = "symbols[(offset len) + (c-lo)]?.getD 0"
    assert block.count(needle) == 1
    block = block.replace(needle, "symbols ((offset len) + (c-lo))")
    needle = "lengths[caseIndex]?.getD 0"
    assert block.count(needle) == 1
    block = block.replace(needle, "lengths caseIndex")
    assert not re.search(r"\b(first|after|offset|symbols|lengths)\[", block)
    assert word_definition in block
    assert re.search(r"private def words : Array Nat := #\[(.*?)\]",
                     block, re.S)[0] == word_definition

    def get(name: str, index: int, use_pack: bool) -> int:
        if use_pack and name in packed:
            width, word = packed[name]
            return (word >> (width * index)) & ((1 << width) - 1)
        values = arrays[name]
        return values[index] if index < len(values) else 0

    def decode(index: int, use_pack: bool) -> list[int]:
        x = get("words", index, False)
        result = []
        for _ in range(get("lengths", index, use_pack)):
            prefix = 0
            for length in range(1, 18):
                prefix = 2 * prefix + x % 2
                x >>= 1
                lo = get("first", length, use_pack)
                hi = get("after", length, use_pack)
                if lo <= prefix < hi:
                    result.append(get("symbols",
                                      get("offset", length, use_pack) + prefix - lo,
                                      use_pack))
                    break
            else:
                result.append(0)
        return result

    decoded = [decode(i, False) for i in range(990)]
    assert decoded == [decode(i, True) for i in range(990)]
    assert sum(map(len, decoded)) == 71287
    assert len(decoded[373]) == 1694
    rendered = source.replace(original, block, 1)
    manifest = {
        "status": "UNTRUSTED_CHOICES_TABLE_PYTHON_ROUNDTRIP_ACCEPTED",
        "lean_kernel_status": "NOT_RUN_BY_THIS_GENERATOR",
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "rendered_sha256": hashlib.sha256(rendered.encode()).hexdigest(),
        "source_bytes": len(source.encode()),
        "rendered_bytes": len(rendered.encode()),
        "original_namespace_sha256": hashlib.sha256(original.encode()).hexdigest(),
        "packed_namespace_sha256": hashlib.sha256(block.encode()).hexdigest(),
        "original_namespace_bytes": len(original.encode()),
        "packed_namespace_bytes": len(block.encode()),
        "word_definition_sha256": hashlib.sha256(word_definition.encode()).hexdigest(),
        "word_definition_unchanged": True,
        "tables": metadata,
        "decoded_cases": 990,
        "decoded_choices": 71287,
        "hard_case": 373,
        "hard_case_length": 1694,
        "decoded_lists_sha256": hashlib.sha256(
            json.dumps(decoded, separators=(",", ":")).encode()).hexdigest(),
        "saved_source_bytes": len(original.encode()) - len(block.encode()),
    }
    return rendered, manifest


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--manifest", type=Path)
    args = parser.parse_args()
    rendered, manifest = pack(args.source.read_text())
    assert len(rendered.encode()) <= 524288, "Rendered candidate exceeds 512 KiB"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered)
    manifest_path = args.manifest or args.output.with_suffix(".choices.json")
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
