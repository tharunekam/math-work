"""Generate concrete Lean exclusion checks from the auditable six-site catalogue.

The generator writes the exact root code and all chart inputs into Lean. The
numeric computations here choose data only. Every generated proof asks the
stock kernel to recompute the Boolean result.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


def natural_list(items):
    return "[" + ",".join(map(str, items)) + "]"


def kernel_module(name, masks, root_codes):
    lines = [
        "module",
        "prelude",
        "public import DenseOrbit",
        "public import DenseForbiddenWords",
        "public section",
        "namespace Erdos132.DenseProjection." + name,
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "@[expose] def testMasks : List Nat := " + natural_list(masks),
    ]
    for root_id, code in root_codes:
        lines.extend([
            f"theorem excludes_{root_id} :",
            f"    (charts 6 (List.range 6)).all (accepts badWord testMasks {code}) = true := by",
            "  decide +kernel",
        ])
    lines += ["end Erdos132.DenseProjection." + name]
    for root_id, _ in root_codes:
        lines += [f"#print axioms Erdos132.DenseProjection.{name}.excludes_{root_id}"]
    return "\n".join(lines) + "\n"


def decision_tree(words, indent):
    if not words:
        return "false"
    if len(words) <= 4:
        return "(" + " || ".join(f"(x == {v})" for v in words) + ")"
    middle = len(words) // 2
    return (f"(if x < {words[middle]} then\n{indent}  "
            + decision_tree(words[:middle], indent + "  ")
            + f"\n{indent}else\n{indent}  "
            + decision_tree(words[middle:], indent + "  ") + ")")


def bank_source(bank):
    lines = ["module", "prelude", "public import DenseProjection", "public section",
             "namespace Erdos132.DenseProjection"]
    for mask, words in bank.items():
        assert words == sorted(set(words))
        lines += [f"@[expose] def badMask{mask} (x : Nat) : Bool :=",
                  "  " + decision_tree(words, "  ")]
    lines += ["@[expose] def badWord : Nat → Nat → Bool"]
    for mask in bank:
        lines += [f"  | {mask}, x => badMask{mask} x"]
    lines += ["  | _, _ => false", "end Erdos132.DenseProjection"]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("bank", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--first-id", type=int, default=5359)
    parser.add_argument("--last-id", type=int, default=5469)
    parser.add_argument("--mask", action="append", type=int)
    args = parser.parse_args()
    raw = args.catalogue.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e"
    roots = []
    for row in raw.decode().splitlines():
        i, flag, n, w = row.split()
        if flag == "K" and n == "6":
            code = sum(int(c) * 4**j for j, c in enumerate(w))
            roots.append((int(i), code))
    assert [r[0] for r in roots] == list(range(5359, 5470))
    bank = json.loads(args.bank.read_text())
    assert sum(map(len, bank.values())) == 1928 and len(bank) == 62
    requested = args.mask or list(map(int, bank))
    assert all(str(m) in bank for m in requested)
    assert 5359 <= args.first_id <= args.last_id <= 5469
    selected = [r for r in roots if args.first_id <= r[0] <= args.last_id]
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "DenseForbiddenWords.lean").write_text(bank_source(bank), encoding="utf-8")
    (args.out / "DenseOrbitBatch.lean").write_text(
        kernel_module("Batch", requested, selected), encoding="utf-8"
    )


if __name__ == "__main__":
    main()
