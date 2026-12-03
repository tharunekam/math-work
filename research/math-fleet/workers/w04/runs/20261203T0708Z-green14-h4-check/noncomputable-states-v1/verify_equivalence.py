"""Check the reversible state-name and declaration-modifier changes in a file pair."""

import argparse
import hashlib
import json
import re
from pathlib import Path


KNOWN_INPUTS = {
    "b2c9e384b5ccdbf4994f500b16550fbca21f959b495932c5d2f95237ed22b58f": (1336, 1869),
    "c129a67673968141eb0c165092670fc898622a487bb852509ff5829efdb293ac": (1336, 0),
}
OLD_TOKEN = re.compile(r"(?<![\w'])t(117|118)_([0-9]+)(?![\w'])")
NEW_TOKEN = re.compile(r"(?<![\w'])(z|y)([0-9]+)(?![\w'])")
DECLARATION = re.compile(r"^private noncomputable def ([zy][0-9]+) : State := ", re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(before, after):
    base = before.read_bytes()
    variant = after.read_bytes()
    state_counts = KNOWN_INPUTS[digest(base)]
    original = base.decode()
    changed = variant.decode()
    if NEW_TOKEN.search(original) or OLD_TOKEN.search(changed):
        raise ValueError("State name collision or old identifier retained")
    names = DECLARATION.findall(changed)
    expected = [f"{prefix}{i}" for prefix, count in zip("zy", state_counts) for i in range(count)]
    if names != expected:
        raise ValueError("State declarations differ from the complete, ordered inventory")

    # Reverse only exact declaration headers and whole identifiers, including any
    # identifiers inside the diagnostic pilot's typed guard.
    stripped = DECLARATION.sub(r"private def \1 : State := ", changed)
    old_prefix = {"z": "t117_", "y": "t118_"}
    restored, occurrences = NEW_TOKEN.subn(lambda m: old_prefix[m[1]] + m[2], stripped)
    if restored.encode() != base:
        raise ValueError("Inverting the two changes did not restore the input bytes")
    saved = occurrences * 4
    added = len(names) * len("noncomputable ")
    if len(variant) - len(base) != added - saved:
        raise ValueError("Net size change disagrees with the token inventory")
    return {
        "input_sha256": digest(base),
        "output_sha256": digest(variant),
        "restored_sha256": digest(restored.encode()),
        "output_bytes": len(variant),
        "original_lines": base.count(b"\n"),
        "output_lines": variant.count(b"\n"),
        "renamed_occurrences": occurrences,
        "state_declarations_p117": state_counts[0],
        "state_declarations_p118": state_counts[1],
        "identifier_bytes_saved": saved,
        "modifier_bytes_added": added,
        "exact_inverse_verified": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.before, args.after), sort_keys=True))
