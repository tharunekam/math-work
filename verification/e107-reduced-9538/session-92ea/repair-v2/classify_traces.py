#!/usr/bin/env python3
"""Classify frozen E107 checker inputs; this is not a Lean proof."""
from __future__ import annotations
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

ORIGINAL = "e846137a754b69cb4dfec5e82ffae9845a6d5c78"
DIGEST = "26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb"


def classify(path):
    data = Path(path).read_bytes()
    if len(data) != 413309 or sha256(data).hexdigest() != DIGEST:
        raise ValueError("Not the authenticated original split-42 source")
    if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != ORIGINAL:
        raise ValueError("Original Git blob differs")
    text = data.decode()
    section = text.split("private def splitHints :", 1)[1].split("private def complete", 1)[0]
    split = [int(k) for k in re.findall(r"^\s*\|\s*(\d+)\s*=>", section, re.M)]
    mask = int(re.search(r"private def compactCaseMask : Nat := (0x[0-9a-f]+)", text)[1], 16)
    table = int(re.search(r"private def compactCaseTable : Nat := (0x[0-9a-f]+)", text)[1], 16)
    chain_text = re.search(r"private def compactChainData : Array Nat := #\[(.*?)\]", text, re.S)[1]
    chains = [int(token.strip(), 0) for token in chain_text.split(",") if token.strip()]
    compact = [k for k in range(990) if (mask >> k) & 1]
    if mask >> 990 or len(compact) != 101 or len(split) != 42 or len(set(split)) != 42:
        raise ValueError("Unexpected masks or repeated split indices")
    if set(compact) & set(split) or not all(0 <= i < 990 for i in split):
        raise ValueError("Unexpected overlap or out-of-domain split")
    entries = []
    # Replay the seven-round compactFind lookup in the source, including bounds.
    for i in compact:
        lo, hi = 0, 101
        for _ in range(7):
            mid = (lo + hi) // 2
            code = (table >> (15 * mid)) % 32768
            k, idx = divmod(code, 32)
            if i == k:
                count = chains[idx] % 256
                if count <= 0:
                    raise ValueError("Compact row unexpectedly falls back to reconstruction")
                entries.append({"index": i, "chainIndex": idx, "parents": count})
                break
            if i < k:
                hi = mid
            else:
                lo = mid + 1
        else:
            raise ValueError(f"Compact case {i} not found with the source lookup")
    fallback = set(range(990)) - set(compact) - set(split)
    if len(fallback) != 847 or min(fallback) != 10 or entries[0] != {"index": 0, "chainIndex": 0, "parents": 12}:
        raise ValueError("Unexpected certificate profile")
    def blocks(width, window):
        result = []
        for lo in range(0, 990, width):
            hi = min(lo + width, 990)
            interval = set(range(lo, hi))
            c, s, f = (len(interval.intersection(xs)) for xs in (compact, split, fallback))
            if c+s+f != hi-lo:
                raise ValueError("Incomplete case partition")
            if window:
                result.append({"lo": lo, "hi": hi, "split": s, "compact_unsplit": c, "reconstructed": f})
            else:
                result.append({"lo": lo, "hi": hi, "compact": c, "split": s, "reconstructed": f})
        return result
    return {
        "scope": "static_source_classification_not_Lean_verification",
        "source": {"repository": "tharunekam/math-work", "git_blob": ORIGINAL, "bytes": len(data), "sha256": DIGEST},
        "counts": {"total": 990, "compact": len(compact), "split": len(split), "reconstructed": len(fallback)},
        "four_windows": blocks(256, True), "original_32_case_blocks": blocks(32, False),
        "compact_cases": entries, "split_indices": split, "first_reconstructed_indices": sorted(fallback)[:20],
        "diagnostic_interpretation": {
            "case_0": "Compact single-step certificate. A pass tests base construction and resolution but not the fallback trace reconstruction.",
            "case_10": "Fallback trace reconstruction. A separate focused measurement is needed before inferring full-window feasibility.",
            "all_990": "Neither static classification nor singleton success verifies all cases.",
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="413309-byte frozen Original.lean")
    parser.add_argument("--compare", type=Path, help="Require a JSON profile to match exactly")
    args = parser.parse_args()
    profile = classify(args.original)
    if args.compare and json.loads(args.compare.read_text()) != profile:
        raise ValueError("Saved profile does not match source")
    print(json.dumps(profile, indent=2))
