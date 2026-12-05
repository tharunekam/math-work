"""Reindex the 4,835 verified six-site determinant proofs by their exact catalogue IDs."""
import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path

from emit_pattern_certificate import emit_compact
from four_colour_kernel import HEADER

FIRST, END, SHARDS, BATCH = 524, 5359, 8, 8
CATALOGUE = "896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e"
EXCLUSIONS = "94c5dc3d873369b110475a60aca8476ee4993172f6729d3c89fcb5893671b0d1"
NAMESPACE = "Erdos132.Coverage.SixForbidden"
OPENS = [
    "open Erdos132.Coverage.Catalogue Erdos132.Coverage.Early",
    "open Erdos132.Coverage.AlgebraicCatalogue Erdos132.PatternRestriction",
]
END_NS = f"end {NAMESPACE}"


def span(shard):
    return (FIRST + shard * (END - FIRST) // SHARDS,
            FIRST + (shard + 1) * (END - FIRST) // SHARDS)


def write(out, name, lines):
    (out / f"{name}.lean").write_text("\n".join(lines) + "\n")


def aggregate(lines, pieces, name):
    while len(pieces) > 1:
        merged = []
        for ix in range(0, len(pieces), 2):
            a, b, left = pieces[ix]
            if ix + 1 == len(pieces):
                merged.append(pieces[ix])
                continue
            c, d, right = pieces[ix+1]
            if c != b:
                raise ValueError(f"disconnected certificate ranges: {b}, {c}")
            sub = f"{name}_{a}_{d}"
            lines.append(f"theorem {sub} : Between impossibleAt {a} {d} := split {left} {right}")
            merged.append((a, d, sub))
        pieces = merged
    a, b, proof = pieces[0]
    lines.append(f"theorem {name} : Between impossibleAt {a} {b} := {proof}")


def rows(base):
    raw = (base / "models.tsv").read_bytes()
    cert = gzip.decompress((base / "four-6.jsonl.gz").read_bytes())
    if hashlib.sha256(raw).hexdigest() != CATALOGUE or hashlib.sha256(cert).hexdigest() != EXCLUSIONS:
        raise ValueError("source digest mismatch")
    wanted = {}
    for i, line in enumerate(raw.decode().splitlines()):
        ident, tag, n, pattern = line.split()
        if int(ident) != i or ((tag, n) == ("F", "6")) != (FIRST <= i < END):
            raise ValueError(f"invalid six-site catalogue partition at ID {i}")
        if FIRST <= i < END:
            wanted[tuple(map(int, pattern))] = i
    by_id = {}
    for line in cert.splitlines():
        row = json.loads(line)
        if row["n"] != 6:
            raise ValueError("expected exactly six sites")
        ident = wanted[tuple(row["pattern"])]
        if ident in by_id:
            raise ValueError(f"duplicate certificate for {ident}")
        by_id[ident] = row
    if set(by_id) != set(range(FIRST, END)):
        raise ValueError("incomplete six-site certificate archive")
    return by_id


def generate(base, out, shard):
    out.mkdir(parents=True, exist_ok=True)
    if shard == "all":
        modules = [f"SixFShard{s}" for s in range(SHARDS)]
        lines = [*(f"import {mod}" for mod in modules), f"namespace {NAMESPACE}", *OPENS]
        aggregate(lines, [(*span(s), f"shard{s}") for s in range(SHARDS)], "fullRange")
        lines += ["theorem all_impossible (i : Id) (lo : 524 ≤ i.val) (hi : i.val ≤ 5358) :",
                  "    ¬ Realizable (packed 6 (codes i)) := by",
                  "  have proof := fullRange i.val lo (by omega)",
                  "  unfold impossibleAt at proof",
                  "  rw [numbered_val] at proof",
                  "  exact proof", END_NS, f"#print axioms {NAMESPACE}.all_impossible"]
        write(out, "AllSixRootObstructions", lines)
        return

    shard = int(shard)
    if shard not in range(SHARDS):
        raise ValueError("shard out of range")
    by_id = rows(base)
    lo, hi = span(shard)
    modules, ranges = [], []
    for a in range(lo, hi, BATCH):
        b = min(a + BATCH, hi)
        mod = f"SixFPage{a}"
        modules.append(mod)
        ranges.append((a, b, f"page{a}"))
        lines = ["import SixForbidden", HEADER, "set_option maxHeartbeats 2000000"]
        for ident in range(a, b):
            row = by_id[ident]
            original = emit_compact(row)
            if not original.startswith(HEADER):
                raise ValueError("unrecognized import prefix")
            proof = original.removeprefix(HEADER).replace("Erdos132.CompactPattern.", "Erdos132.FullSixPattern.")
            for binder in ("hp", "hx"):
                symbol = rf"\b{binder}\b"
                if len(re.findall(symbol, proof)) == 1:
                    proof = re.sub(symbol, "_" + binder, proof)
            digits = row["pattern"]
            k = 1 + max(digits)
            code = sum(c * 4**i for i, c in enumerate(digits))
            ns = "Erdos132.FullSixPattern.P" + "_".join(map(str, digits))
            lines += [proof, f"namespace {NAMESPACE}", *OPENS,
                      f"theorem actual{ident} : impossibleAt {ident} := by",
                      f"  change ¬ Realizable (packed 6 {code})",
                      f"  exact of_table (by decide : {k} ≤ 4) {code} {ns}.colours (by decide) {ns}.impossible",
                      f"theorem one{ident} : Between impossibleAt {ident} {ident+1} := single (i := {ident}) actual{ident}",
                      END_NS]
        lines += [f"namespace {NAMESPACE}", *OPENS]
        aggregate(lines, [(i, i+1, f"one{i}") for i in range(a, b)], f"page{a}")
        lines += [END_NS, f"#print axioms {NAMESPACE}.page{a}"]
        write(out, mod, lines)
    (out / "pages.txt").write_text("\n".join(modules) + "\n")
    lines = [*(f"import {mod}" for mod in modules), f"namespace {NAMESPACE}", *OPENS]
    aggregate(lines, ranges, f"shard{shard}")
    lines += [END_NS, f"#print axioms {NAMESPACE}.shard{shard}"]
    write(out, f"SixFShard{shard}", lines)
    print(f"Prepared IDs [{lo}, {hi}), {hi-lo} algebraic exclusions, {len(modules)} pages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("shard", help="0..7 or all")
    args = parser.parse_args()
    generate(args.certificates, args.output, args.shard)
