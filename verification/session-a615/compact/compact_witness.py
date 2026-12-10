"""Convert the 632 model entries to checked-forward-map lookup records.

Only the untrusted certificate producer is compacted. No proof is supplied
by this conversion; every final certificate must still pass its Lean checker.
"""
from pathlib import Path
import argparse
import collections
import hashlib
import json
import re

WORD = 210
MASK = (1 << WORD) - 1
PATTERN = re.compile(
    r"indexedWitness ([012]) (true|false) (0x[0-9a-f]+) (0x[0-9a-f]+) "
    r"(0x[0-9a-f]+) (0x[0-9a-f]+)"
)


def inverse(word):
    result = 0
    used = set()
    for i in range(35):
        image = (word >> (6 * i)) % 64
        if image >= 35 or image in used:
            raise ValueError("not a permutation")
        used.add(image)
        result |= i << (6 * image)
    return result


def compact(source, helper):
    counts = collections.Counter()

    def convert(m):
        model = int(m[1])
        flip = m[2] == "true"
        p, ip, l, il = (int(x, 16) for x in m.groups()[2:])
        if any(x >= (1 << WORD) for x in [p, ip, l, il]):
            raise ValueError("map exceeds 35 six-bit labels")
        if inverse(p) != ip or inverse(l) != il:
            raise ValueError("inverse map disagrees with input")
        word = model + (4 if flip else 0) + (p << 3) + (l << 213)
        p0 = (word >> 3) & MASK
        l0 = (word >> 213) & MASK
        restored = (word % 4, bool(word & 4), p0, inverse(p0), l0, inverse(l0))
        assert restored == (model, flip, p, ip, l, il)
        counts[f"{model}:{str(flip).lower()}"] += 1
        return f"unpackSmallModel {hex(word)}"

    output, number = PATTERN.subn(convert, source)
    if number != 632:
        raise ValueError(f"expected 632 input table entries, got {number}")
    marker = "private def witnessBucket0 : Nat → ModelWitness"
    first = output.index(marker)
    for option in ["set_option maxHeartbeats 0 in\n", "set_option maxRecDepth 100000 in\n"]:
        if output[:first].endswith(option):
            first -= len(option)
    return output[:first] + helper.strip() + "\n\n" + output[first:], dict(sorted(counts.items()))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--helper", type=Path, default=Path(__file__).with_name("CompactWitness.part"))
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    before = args.input.read_bytes()
    helper = args.helper.read_bytes()
    output, counts = compact(before.decode(), helper.decode())
    after = output.encode()
    args.output.write_bytes(after)
    receipt = {
        "session_id": "sess-20261210-0059-a615", "status": "EXACT_TABLE_ROUNDTRIP",
        "source_sha256": sha(before), "source_bytes": len(before),
        "helper_sha256": sha(helper), "converted_sha256": sha(after),
        "converted_bytes": len(after), "net_saved_bytes": len(before) - len(after),
        "entries": sum(counts.values()), "counts": counts,
        "scope": "All 632 input maps and inverses were restored exactly by an independent numeric check. This is not a proof of the target, and the Lean semantic checker remains mandatory."
    }
    if args.receipt:
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()
