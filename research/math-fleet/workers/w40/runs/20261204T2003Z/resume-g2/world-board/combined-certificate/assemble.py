"""Combine the separately verified disjoint interval seed and shortened geometric row tape."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re

BASIS = "6db3ea72e7c23ba2cc27c8c5fb75df26300a54f15cb49826a419147b9a11f4da"
TAPE = "ef9eb64701b7b7abf77dfc6f42f44285d6cb18875d300fe93569301e983c6655"
START = "namespace W40TrieSeed\n"
END = "end W40TrieGlobalInitial\n"
ALIASES = (
    ("W40TrieGlobalInitial.normalized.val", "W40DisjointInitial.normalized"),
    ("W40TrieGlobalInitial.width", "W40DisjointInitial.width"),
    ("W40TrieGlobalInitial.good", "W40DisjointInitial.good"),
)


def read_input(path, expected_digest):
    raw = lzma.decompress(path.read_bytes())
    if sha256(raw).hexdigest() != expected_digest:
        raise ValueError(f"Incorrect input digest for {path}")
    return raw.decode("utf-8")


def remap_uses(source):
    for old, new in ALIASES:
        if source.count(old) != 1:
            raise ValueError(f"Expected one use of {old}")
        source = source.replace(old, new)
    return source


def seed_parts(source):
    if source.count(START) != 1 or source.count(END) != 1:
        raise ValueError("Ambiguous original seed boundary")
    before, body = source.split(START)
    body, after = body.split(END)
    return before, START + body + END, after


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("base", "tape", "balanced", "output"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--balanced-sha256", required=True)
    args = parser.parse_args()
    base = read_input(args.base, BASIS)
    tape = read_input(args.tape, TAPE)
    balanced = read_input(args.balanced, args.balanced_sha256)
    head, old_seed, tail = seed_parts(base)
    tape_head, tape_seed, tape_tail = seed_parts(tape)
    if old_seed != tape_seed or head != tape_head:
        raise ValueError("The prefix-tape source changed the original seed or its prerequisites")
    mapped_tail = remap_uses(tail)
    if not balanced.startswith(head) or not balanced.endswith(mapped_tail):
        raise ValueError("Balanced source changed material outside the certified seed seam")
    new_seed = balanced[len(head):len(balanced)-len(mapped_tail)]
    if new_seed.count("namespace W40DisjointInitial\n") != 1:
        raise ValueError("Missing balanced-root inlet")
    marker = "\n    Good v r normalized := all_good Joined0x1899.chunk v r fit"
    if new_seed.count(marker) != 1:
        raise ValueError("Expected the original disjoint proof at the final interval")
    # Supply the two geometric dimensions directly to avoid inferring them by unfolding the joined seed.
    root_pos = new_seed.index("namespace W40DisjointInitial\n")
    proof_pos = new_seed.index("theorem good ", root_pos)
    new_seed = (new_seed[:proof_pos] + "set_option maxRecDepth 100000 in\n"
                + "set_option maxHeartbeats 80000000 in\n" + new_seed[proof_pos:])
    new_seed = new_seed.replace(marker, marker.replace("all_good ", "@all_good 1899 17329 "))
    result = tape_head + new_seed + remap_uses(tape_tail)
    stages = re.findall(r"^def b(\d+) := advance (initial|b\d+) (\d+) (\d+) \(by$", result, re.M)
    expected = [(str(i+1), "initial" if i == 0 else "b"+str(i), str(i), "1") for i in range(220)]
    if stages != expected or not re.search(r"^theorem OMA\.solution\s*:", result, re.M):
        raise ValueError("Incorrect transition sequence or root theorem")
    if "W40TrieGlobalInitial." in result or len(result.encode()) > 524288:
        raise ValueError("Incorrect candidate boundary")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    raw = result.encode()
    args.output.write_bytes(raw)
    compressed = lzma.compress(raw, preset=6)
    args.output.with_suffix(".lean.xz").write_bytes(compressed)
    meta = {"base": BASIS, "prefix_tape": TAPE, "balanced": args.balanced_sha256,
            "source_sha256": sha256(raw).hexdigest(), "source_bytes": len(raw),
            "compressed_sha256": sha256(compressed).hexdigest(), "compressed_bytes": len(compressed),
            "stages": len(stages), "seed_sha256": sha256(new_seed.encode()).hexdigest(),
            "scope": "Exact source composition only. Separate Lean and upstream receipts establish verification."}
    args.output.with_suffix(".json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta), flush=True)


if __name__ == "__main__":
    main()
