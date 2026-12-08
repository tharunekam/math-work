"""Stage exact per-order diagnostics for the packed Erdős 64 candidate.

Run under the pinned Mathlib/Lean environment from packed-row-stock. The result
is a diagnostic of ordinary kernel decisions, separate from the stock verdict.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

CANDIDATE_SHA = "a611ea504218a46a567f85a8d2a6f29fe734c62b05131705c4eba771b66fb141"
VERIFIER_BLOB = "fa11c9467f3f6fd4de9623065566a78c1806f903"
DECLARATIONS = [
    "W402.LongestPath.PackedBoard.rowBits_mem",
    "W402.LongestPath.PackedBoard.embedding_of_positive",
    "W402.LongestPath.PackedBoard.real_included",
    "W402.EndpointMasks.sweepRowsAll_eq",
    "W402.LongestPath.PackedBoard.fastChildren_eq",
    "W402.LongestPath.Fixed.not_real_of_visit",
    "W402.LongestPath.Fixed.bounded_two_defects_of_wire",
]
NS = "W402.LongestPath.Fixed"
ALL = tuple(range(3, 22))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stage(candidate_path, verifier_path, stage_path, selected, timeout):
    source = candidate_path.read_bytes()
    if digest(source) != CANDIDATE_SHA:
        raise ValueError("candidate differs from the pinned repaired graph proof")
    verifier = verifier_path.read_bytes()
    sha = hashlib.sha1(b"blob " + str(len(verifier)).encode() + b"\0" + verifier).hexdigest()
    if sha != VERIFIER_BLOB:
        raise ValueError("unexpected original W402 verifier")

    # Capture separators and newlines too, so concatenation reconstructs the
    # exact pinned single-file source, including the registered conclusion.
    matches = list(re.finditer(rb"(?m)^namespace W402\.LongestPath\.Fixed\.P(\d\d)\n", source))
    if tuple(int(m[1]) for m in matches) != ALL:
        raise ValueError("unexpected packet order list")
    suffix_start = source.index(b"namespace W402.LongestPath.Fixed\n", matches[-1].end())
    first = source[:matches[0].start()]
    blocks = [source[m.start():n] for m, n in zip(matches, [m.start() for m in matches[1:]] + [suffix_start])]
    suffix = source[suffix_start:]
    if first + b"".join(blocks) + suffix != source:
        raise ValueError("source boundaries lost bytes")
    # The only canonical names outside the numerical declarations occur in the
    # first import and the last alias. This is the original helper diagnostic's
    # Mathlib-only environment. Keep both omitted spans in the provenance.
    first_line, prefix = first.split(b"\n", 1)
    footer, alias = suffix.rsplit(b"theorem OMA.solution", 1)
    if not first_line.startswith(b"import OMAReductions.") or b"OMA." not in alias:
        raise ValueError("unexpected canonical declaration")
    output = stage_path / "local-balls"
    output.mkdir(parents=True, exist_ok=True)
    (output / "verify_modules.py").write_bytes(verifier)
    specs = {}
    def module(name, raw, imports, exports):
        audits = "".join(f"#print axioms {symbol}\n" for symbol in exports).encode()
        payload = raw + b"\n" + audits
        (stage_path / (name + ".lean")).write_bytes(payload)
        specs[name] = dict(path=name + ".lean", sha256=digest(payload), imports=imports,
                           exports=exports, timeout_seconds=timeout)

    module("PackedHelpers", prefix, [], DECLARATIONS)
    table = []
    for order, block in zip(ALL, blocks):
        name = f"P{order:02d}"
        if block.count(f"theorem checked : (packet.visit {order}).isSome = true := by\n  decide +kernel".encode()) != 1:
            raise ValueError(f"unexpected kernel goal for order {order}")
        table.append(dict(order=order, source_sha256=digest(block), bytes=len(block)))
        if order in selected:
            module(name, b"import PackedHelpers\n" + block, ["PackedHelpers"], [f"{NS}.{name}.checked"])
    if set(selected) == set(ALL):
        names = [f"P{x:02d}" for x in ALL]
        imports = "".join(f"import {name}\n" for name in names)
        module("PackedComposition", imports.encode() + footer, names, [f"{NS}.bounded_two_defects"])
    (output / "kernel-inputs.json").write_text(json.dumps(specs, indent=2) + "\n")
    provenance = dict(original_certificate_commit="8553b28b6f9e45d633daa5a2a13090a59b2106da",
                      original_sha256=digest(source), compiler_verifier_blob=sha,
                      selected_orders=selected, original_prefix_sha256=digest(first),
                      original_suffix_sha256=digest(suffix),
                      original_import=first_line.decode(),
                      original_final_declaration=(b"theorem OMA.solution" + alias).decode().strip(),
                      packets=table)
    (stage_path / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(f"{len(specs)} kernel modules staged, covering orders {list(selected)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("stage", type=Path)
    parser.add_argument("--orders", nargs="+", type=int, choices=ALL, default=list(ALL))
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    if args.timeout < 1 or len(set(args.orders)) != len(args.orders):
        parser.error("timeouts must be positive and each selected order must occur once")
    stage(args.candidate, args.verifier, args.stage, sorted(args.orders), args.timeout)
