#!/usr/bin/env python3
"""Pinned, offline E107 Copy33/bounded373 conversion to the existing A639 API.

This program produces candidate data, not a Lean proof or a checker verdict.
It replays each original inference using its original arithmetic, compares
every cut with the accepted R2's A639 combine, and separately replays the
encoded output against the canonical packed base and all fourteen units.
No source, runtime, object, or remote repository is modified.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path


SESSION = "sess-20261211-2248-l8f5"
INPUTS_SHA = "44a22993bc644ab85180123fa41441a085fb7c6cfe795a9dceea99cde6edbfcb"
ROOT_SHA = "0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39"
ROOT_BLOB = "a886cd9b3bd214dbc45461a2d125921943bc177d"
ROOT_COMMIT = "126e38124895316bf9e9ed1c10482d7a85a187b9"
ROOT_PATH = (
    "verification/e107-reduced-9538/session-3823/canonical-r2/candidate/"
    "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean"
)
COPY_INDICES = [
    10, 12, 27, 33, 45, 49, 53, 57, 60, 63, 114, 170, 174, 194, 203, 207,
    208, 339, 504, 525, 543, 567, 568, 569, 579, 825, 890, 894, 905, 921,
    928, 954, 984,
]
UNIT_PAIRS = [
    (2, 3), (212, 213), (394, 395), (550, 551), (682, 683), (792, 793),
    (882, 883), (954, 955), (1010, 1011), (1052, 1053), (1082, 1083),
    (1102, 1103), (1114, 1115), (1120, 1121),
]
START = 9552
TAUT = (1, 1)
EMPTY = (0, 0)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def jbytes(value) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def identity(data: bytes) -> dict:
    return {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}


class Obstruction(Exception):
    def __init__(self, reason: str, **detail):
        super().__init__(reason)
        self.detail = {"reason": reason, **detail}


def need(ok: bool, reason: str, **detail):
    if not ok:
        raise Obstruction(reason, **detail)


def only(pattern: str, text: str, label: str, flags=0) -> str:
    values = re.findall(pattern, text, flags)
    need(len(values) == 1, "source-pattern-cardinality", label=label, matches=len(values))
    return values[0]


def numbers(body: str) -> list[int]:
    # Only data literals and commas/whitespace are accepted; never eval source.
    need(re.fullmatch(r"\s*(?:(?:0x[0-9a-fA-F]+|[0-9]+)\s*,\s*)*"
                      r"(?:(?:0x[0-9a-fA-F]+|[0-9]+)\s*)?", body) is not None,
         "nonliteral-nat-list")
    return [int(x, 16 if x.startswith("0x") else 10)
            for x in re.findall(r"0x[0-9a-fA-F]+|[0-9]+", body)]


def source(module: str, by_module: dict, reference: Path) -> tuple[str, dict]:
    need(module in by_module, "module-not-in-pinned-manifest", module=module)
    row = by_module[module]
    path = reference / (module + ".lean")
    data = path.read_bytes()
    got = identity(data)
    need(all(got[k] == row[k] for k in got), "source-identity-mismatch",
         module=module, expected={k: row[k] for k in got}, actual=got)
    pin = {"repository": "tharunekam/math-work", "module": module,
           "path": row["path"], "commit": row["snapshot_commit"], **got}
    return data.decode(), pin


def mask_clause(literals: list[int]) -> tuple[int, int]:
    pos = neg = 0
    for lit in literals:
        if lit % 2 == 0:
            pos |= 1 << (lit // 2)
        else:
            neg |= 1 << (lit // 2)
    return pos, neg


def mask_json(c: tuple[int, int]) -> list[str]:
    return [hex(c[0]), hex(c[1])]


def canonical_data(text: str) -> tuple[list[tuple[int, int]], list[int], dict]:
    packed_literal = only(r"^private def packed : Nat := (0x[0-9a-fA-F]+)$",
                          text, "canonical-packed", re.M)
    tables = re.findall(r"^private def validWords : Array Nat := #\[(.*?)\]$", text, re.M)
    need(len(tables) == 2 and tables[0] == tables[1], "canonical-validWords-duplicates")
    words = numbers(tables[0])
    need(len(words) == 990, "canonical-word-count", actual=len(words))
    packed = int(packed_literal, 16)
    base = []
    for i in range(9538):
        w = (packed >> (38 * i)) & 274877906943
        slots = [(w >> 2) & 4095, (w >> 14) & 4095, (w >> 26) & 4095]
        base.append(mask_clause(slots[:w % 4]))
    return base, words, {
        "packed_literal_sha256": sha(packed_literal.encode()),
        "validWords_literal_sha256": sha(tables[0].encode()),
        "base_rows": len(base), "valid_words": len(words),
        "base_masks_sha256": sha(jbytes([mask_json(c) for c in base])),
        "unit_pairs": UNIT_PAIRS,
    }


def units_at(i: int, words: list[int]) -> list[int]:
    w = words[i] if i < len(words) else 0
    return [pair[0] if (w >> j) & 1 else pair[1] for j, pair in enumerate(UNIT_PAIRS)]


def basis_at(i: int, base, words) -> list[tuple[int, int]]:
    return base + [mask_clause([lit]) for lit in units_at(i, words)]


def cut(a: tuple[int, int], b: tuple[int, int], p: int) -> tuple[int, int]:
    bit = 1 << p
    return (a[0] ^ bit) | b[0], a[1] | (b[1] ^ bit)


def pivot_index(mask: int) -> int:
    # Exactly BoundCore.pivotSearch 11 mask 0, including mask = 0.
    offset = 0
    for fuel in range(10, -1, -1):
        shift = 1 << fuel
        high = mask >> shift
        if high != 0:
            mask = high
            offset += shift
    return offset


def old_resolve(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    forward = a[0] & b[1]
    return cut(b, a, pivot_index(b[0] & a[1])) if forward == 0 else cut(a, b, pivot_index(forward))


def remove(a: tuple[int, int], b: tuple[int, int], m: int) -> tuple[int, int]:
    if m == 0 or (m & (m - 1)) != 0:
        return a
    return (a[0] ^ m) | b[0], a[1] | (b[1] ^ m)


def combine(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    forward = a[0] & b[1]
    return remove(b, a, b[0] & a[1]) if forward == 0 else remove(a, b, forward)


class Reader:
    """CopyCore's two-refill bit reader, with diagnostic observations only."""

    def __init__(self, data: bytes):
        self.data = data
        self.pos = self.bits = self.buf = 0
        self.refills = self.padded_refills = self.wide_pairs = 0

    def refill(self):
        self.refills += 1
        if self.pos + 1 < len(self.data):
            a, b = self.data[self.pos:self.pos + 2]
            self.pos += 2
            da = max(0, a - (36 if a > 92 else 35))
            db = max(0, b - (36 if b > 92 else 35))
            value = da + 91 * db
            self.wide_pairs += int(value >= 8192)
            self.buf |= value << self.bits
        else:
            self.pos = len(self.data)
            self.padded_refills += 1
        self.bits += 13

    def take(self, width: int) -> int:
        if self.bits < width:
            self.refill()
        if self.bits < width:
            self.refill()
        value = self.buf & ((1 << width) - 1)
        self.bits = max(0, self.bits - width)
        self.buf >>= width
        return value


def decode_copy(packet: list[str]) -> tuple[list[list[int]], dict]:
    data = "".join(packet).encode("utf-8")
    reader = Reader(data)
    count = reader.take(11)
    rows = []
    history = []
    copied = short = empty = tokens = 0
    for _ in range(count):
        k = reader.take(9)
        parents = []
        for _ in range(k):
            tokens += 1
            x = reader.take(14)
            if x < 11264:
                parents.append(x)
            else:
                copied += 1
                q = x - 11264
                length = reader.take(3) + 2
                old = history[q // 512] if q // 512 < len(history) else []
                copied_parents = old[q % 512:q % 512 + length]
                short += int(len(copied_parents) != length)
                parents.extend(copied_parents)
        empty += int(not parents)
        rows.append(parents)
        history.insert(0, parents)
    return rows, {
        "packet_strings": len(packet), "packet_utf8_bytes": len(data),
        "packet_utf8_sha256": sha(data), "decoded_rows": count,
        "parent_tokens": tokens, "copy_tokens": copied, "short_copy_slices": short,
        "empty_parent_rows": empty, "refills": reader.refills,
        "padded_refills": reader.padded_refills, "wide_base91_pairs": reader.wide_pairs,
        "unused_input_bytes": len(data) - reader.pos,
        "final_reader_bits": reader.bits, "final_reader_buffer": hex(reader.buf),
        "decoded_parent_lists_sha256": sha(jbytes(rows)),
    }


def encode_word(parents: list[int]) -> int:
    first = parents[0] if parents else 0
    rest = parents[1:]
    need(0 <= first < 16384 and all(0 <= x < 16384 for x in rest),
         "a639-parent-width", first=first, max_rest=max(rest, default=0))
    need(len(rest) <= 511, "a639-count-width", rest_count=len(rest))
    word = first | (len(rest) << 14)
    for j, parent in enumerate(rest):
        word |= parent << (23 + 14 * j)
    return word


def unpack(z: int, fuel: int) -> tuple[int, int]:
    pos = neg = 0
    for _ in range(fuel):
        w = z & 4095
        if w == 0:
            break
        bit = 1 << ((w - 1) // 2)
        if w % 2 == 1:
            pos |= bit
        else:
            neg |= bit
        z >>= 12
    return pos, neg


def predict(chunks: list[dict], row: int, fuel=128) -> tuple[int, int]:
    chunk = chunks[row // 64] if row // 64 < len(chunks) else {"offsets": "0x0", "literals": "0x0"}
    offset = (int(chunk["offsets"], 16) >> (12 * (row % 64))) & 4095
    return unpack(int(chunk["literals"], 16) >> (12 * offset), fuel)


def literal_tokens(c: tuple[int, int]) -> list[int]:
    values = []
    for polarity, mask in enumerate(c):
        while mask:
            low = mask & -mask
            var = low.bit_length() - 1
            values.append(2 * var + 1 + polarity)
            mask ^= low
    return sorted(values)


def make_chunks(rows: list[tuple[int, int]]) -> tuple[list[dict], dict]:
    chunks = []
    max_tokens = max_position = max_cells = 0
    for begin in range(0, len(rows), 64):
        cells = []
        offsets = 0
        reused = {}
        for j, clause in enumerate(rows[begin:begin + 64]):
            tokens = literal_tokens(clause)
            need(len(tokens) <= 128, "predicted-unpack-fuel", row=begin + j, literals=len(tokens))
            need(all(0 < x < 4096 for x in tokens), "predicted-literal-width", row=begin + j)
            key = tuple(tokens)
            if key not in reused:
                reused[key] = len(cells)
                cells.extend(tokens + [0])
            position = reused[key]
            need(position < 4096, "predicted-offset-width", row=begin + j, position=position)
            offsets |= position << (12 * j)
            max_tokens = max(max_tokens, len(tokens))
            max_position = max(max_position, position)
        payload = sum(x << (12 * j) for j, x in enumerate(cells))
        max_cells = max(max_cells, len(cells))
        chunks.append({"index": begin // 64, "offsets": hex(offsets), "literals": hex(payload)})
    for j, row in enumerate(rows):
        need(predict(chunks, j) == row, "generated-predicted-roundtrip", row=j)
    return chunks, {"chunk_count": len(chunks), "max_clause_literals": max_tokens,
                    "max_chunk_start_position": max_position, "max_chunk_literal_cells": max_cells}


def replay_encoded(case: dict, basis: list[tuple[int, int]]) -> dict:
    """A separate consumer of final JSON chunks and 14-bit encoded words."""
    need(len(basis) == START, "basis-size")
    need([x["index"] for x in case["chunks"]] == list(range(len(case["chunks"]))),
         "generated-chunk-indices")
    known = list(basis)
    all_words = [int(w, 16) for block in case["blocks"] for w in block]
    cuts = future = 0
    for row, word in enumerate(all_words):
        k = START + row
        first, count, stream = word & 16383, (word >> 14) & 511, word >> 23
        current = known[first] if first < k else TAUT
        future += int(first >= k)
        for _ in range(count):
            parent = stream & 16383
            current = combine(current, known[parent] if parent < k else TAUT)
            future += int(parent >= k)
            stream >>= 14
            cuts += 1
        need(stream == 0, "generated-unused-parent-bits", row=row)
        expected = predict(case["chunks"], row)
        need(current == expected, "generated-a639-replay-mismatch", row=row,
             actual=mask_json(current), expected=mask_json(expected))
        known.append(current)
    need(all_words and known[-1] == EMPTY, "generated-final-not-empty")
    return {"rows": len(all_words), "cuts": cuts, "future_parent_reads": future,
            "start": START, "final_id": len(known) - 1,
            "final_clause": mask_json(known[-1]),
            "learned_masks_sha256": sha(jbytes([mask_json(c) for c in known[START:]])),
            "encoded_words_sha256": sha(jbytes([hex(w) for w in all_words]))}


def convert_copy(i: int, text: str, pin: dict, core_pins: list[dict], base, words) -> tuple[dict, dict]:
    literal = only(rf"^private def packet{i} : List String := (\[.*\])$", text,
                   f"packet{i}", re.M)
    packet = json.loads(literal)
    need(isinstance(packet, list) and all(isinstance(x, str) for x in packet), "packet-type")
    units_literal = only(rf"\bcertified {i} \[([0-9, ]*)\] packet{i} ", text, "copy-units")
    need(numbers(units_literal) == units_at(i, words), "copy-canonical-units-mismatch", index=i)
    need(re.search(rf"theorem fallback{i} : Refuted {i}\s*:=", text) is not None,
         "copy-theorem-index", index=i)
    parents, decoded = decode_copy(packet)
    known = basis_at(i, base, words)
    rows = []
    encoded = []
    cuts = future = max_rest = 0
    for row, ps in enumerate(parents):
        first = ps[0] if ps else 0
        rest = ps[1:]
        max_rest = max(max_rest, len(rest))
        k = START + row
        current = known[first] if first < k else TAUT
        future += int(first >= k)
        for step, parent in enumerate(rest):
            other = known[parent] if parent < k else TAUT
            future += int(parent >= k)
            old = old_resolve(current, other)
            new = combine(current, other)
            need(old == new, "copy-old-resolve-versus-a639-obstruction", index=i,
                 row=row, cut=step, parent=parent, left=mask_json(current),
                 right=mask_json(other), original=mask_json(old), a639=mask_json(new))
            current = old
            cuts += 1
        known.append(current)
        rows.append(current)
        encoded.append(hex(encode_word(ps)))
    need(rows and rows[-1] == EMPTY, "copy-original-final-not-empty", index=i)
    chunks, chunk_stats = make_chunks(rows)
    case = {
        "index": i,
        "chunks": chunks,
        "blocks": [encoded[j:j + 32] for j in range(0, len(encoded), 32)],
        "provenance": {**pin, "decoder_dependencies": core_pins,
                       "packet_literal_sha256": sha(literal.encode()),
                       "packet_utf8_sha256": decoded["packet_utf8_sha256"],
                       "decoded_parent_lists_sha256": decoded["decoded_parent_lists_sha256"]},
        "transformations": [
            "Decode original CopyCore Base91 packet, including newest-first parent-slice history.",
            "Compare every original BoundCore.resolve result with canonical A639.combine.",
            "Encode the same ordered parents as 14-bit A639 words; original empty parents use headD 0.",
            "Pack computed clauses into 64-row chunks using sorted nonzero 12-bit literal IDs, zero terminators, and identical-cell deduplication within each chunk.",
            "Partition generated words into consecutive blocks of at most 32 rows.",
            "Replay final encoded words and chunks against canonical packed rows plus all fourteen original units.",
        ],
    }
    replay = replay_encoded(case, basis_at(i, base, words))
    need(replay["cuts"] == cuts and replay["future_parent_reads"] == future, "copy-replay-counts")
    return case, {"index": i, "source": pin, "decode": decoded, "predicted": chunk_stats,
                  "max_rest_parents": max_rest, "block_lengths": [len(b) for b in case["blocks"]],
                  "original_cut_comparisons": cuts, "generated_replay": replay}


def convert373(text: str, pin: dict, core_pins: list[dict], base, words) -> tuple[dict, dict]:
    chunk_body = only(r"private def chunk \(i : Nat\) : Nat × Nat :=\n(.*?)\n\nprivate def predicted",
                      text, "373-chunks", re.S)
    parts = re.findall(r"  if i = ([0-9]+) then \((0x[0-9a-fA-F]+), (0x[0-9a-fA-F]+)\) else\n", chunk_body)
    # This source uses nested ifs with no explicit `else` token in the pretty layout.
    if not parts:
        parts = re.findall(r"  if i = ([0-9]+) then \((0x[0-9a-fA-F]+), (0x[0-9a-fA-F]+)\) else?\n", chunk_body)
    if not parts:
        parts = re.findall(r"  if i = ([0-9]+) then \((0x[0-9a-fA-F]+), (0x[0-9a-fA-F]+)\)\n", chunk_body)
    need(len(parts) == 24 and [int(x[0]) for x in parts] == list(range(24)), "373-chunk-layout")
    chunks = [{"index": int(i), "offsets": offsets, "literals": literals} for i, offsets, literals in parts]
    source_rows = re.findall(r"private def rows([0-9]+) : List Nat := \[(.*?)\]", text, re.S)
    need([int(x[0]) for x in source_rows] == list(range(47)), "373-block-layout")
    blocks = [numbers(body) for _, body in source_rows]
    need([len(b) for b in blocks] == [32] * 46 + [27], "373-block-lengths")
    oks = re.findall(r"private theorem ok([0-9]+) : checks ([0-9]+) rows\1 = true := by decide \+kernel", text)
    need([(int(i), int(k)) for i, k in oks] == [(i, START + 32 * i) for i in range(47)],
         "373-original-check-starts")
    known = basis_at(373, base, words)
    converted = []
    original_words = [z for block in blocks for z in block]
    row = cuts = future = max_rest = 0
    for block in blocks:
        new_block = []
        for z in block:
            k = START + row
            first, count, stream = z & 16383, (z >> 14) & 511, z >> 23
            current = known[first] if first < k else TAUT
            future += int(first >= k)
            ps = [first]
            max_rest = max(max_rest, count)
            for step in range(count):
                token = stream & ((1 << 26) - 1)
                parent, orientation, pivot = token & 16383, (token >> 14) & 1, (token >> 15) & 2047
                other = known[parent] if parent < k else TAUT
                future += int(parent >= k)
                old = cut(current, other, pivot) if orientation == 0 else cut(other, current, pivot)
                new = combine(current, other)
                need(old == new, "373-explicit-cut-versus-a639-obstruction", index=373,
                     row=row, cut=step, parent=parent, orientation=orientation, pivot=pivot,
                     left=mask_json(current), right=mask_json(other),
                     original=mask_json(old), a639=mask_json(new))
                current = old
                ps.append(parent)
                stream >>= 26
                cuts += 1
            need(stream == 0, "373-unused-explicit-cut-bits", row=row)
            pred72, pred128 = predict(chunks, row, 72), predict(chunks, row, 128)
            need(pred72 == pred128, "373-unpack72-versus128", row=row)
            need(current == pred72, "373-original-predicted-mismatch", row=row,
                 actual=mask_json(current), expected=mask_json(pred72))
            known.append(current)
            new_block.append(hex(encode_word(ps)))
            row += 1
        converted.append(new_block)
    need(known[-1] == EMPTY, "373-original-final-not-empty")
    case = {
        "index": 373, "chunks": chunks, "blocks": converted,
        "provenance": {**pin, "decoder_dependencies": core_pins,
                       "original_chunks_sha256": sha(jbytes(chunks)),
                       "original_explicit_cut_words_sha256": sha(jbytes([hex(z) for z in original_words]))},
        "transformations": [
            "Retain all original 24 predicted chunks and all 47 original block boundaries exactly.",
            "Replay each original 26-bit explicit cut token against the canonical basis and require its result equal canonical A639.combine.",
            "Retain each original 14-bit parent, dropping only its independently compared orientation/pivot fields; retain first parent and cut count.",
            "Require every used original predicted row to decode identically at original fuel 72 and canonical fuel 128.",
            "Replay final 14-bit words and unchanged chunks against the canonical basis; require final id 11050 to be empty.",
        ],
    }
    replay = replay_encoded(case, basis_at(373, base, words))
    need(replay["rows"] == 1499 and replay["final_id"] == 11050 and
         replay["cuts"] == cuts and replay["future_parent_reads"] == future, "373-replay-counts")
    return case, {"index": 373, "source": pin, "chunk_count": len(chunks),
                  "original_chunks_unchanged": True, "original_block_partition_unchanged": True,
                  "block_lengths": [len(b) for b in blocks], "max_rest_parents": max_rest,
                  "original_cut_comparisons": cuts, "generated_replay": replay,
                  "original_explicit_cut_words_sha256": case["provenance"]["original_explicit_cut_words_sha256"]}


def write_json(path: Path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parent = Path(__file__).resolve().parent.parent
    parser.add_argument("--inputs", type=Path, default=parent / "packet/inputs.json")
    parser.add_argument("--reference", type=Path, default=parent / "packet/reference")
    parser.add_argument("--canonical-root", type=Path, default=parent / "interface/accepted-r2-original.lean")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    manifest_bytes = args.inputs.read_bytes()
    need(sha(manifest_bytes) == INPUTS_SHA, "input-manifest-sha256")
    manifest = json.loads(manifest_bytes)
    by_module = {x["module"]: x for x in manifest["modules"]}
    need(len(by_module) == len(manifest["modules"]) == 144, "manifest-module-duplicates")
    root_bytes = args.canonical_root.read_bytes()
    need(len(root_bytes) == 322946 and sha(root_bytes) == ROOT_SHA and blob(root_bytes) == ROOT_BLOB,
         "canonical-root-identity")
    root_text = root_bytes.decode()
    base, words, data_pin = canonical_data(root_text)
    core_text, core_pin = source("CopyCore", by_module, args.reference)
    _, bound_pin = source("BoundCore", by_module, args.reference)
    copy_words = numbers(only(r"^private def validWords : Array Nat := #\[(.*?)\]$", core_text, "copy-validWords", re.M))
    need(copy_words == words, "copy-canonical-validWords-mismatch")
    core_pins = [core_pin, bound_pin]
    cases, details, obstructions = [], [], []
    for i in COPY_INDICES + [373]:
        module = f"Copy{i}" if i != 373 else "E107Bounded373A639"
        text, pin = source(module, by_module, args.reference)
        try:
            if i == 373:
                case, detail = convert373(text, pin, core_pins, base, words)
            else:
                case, detail = convert_copy(i, text, pin, core_pins, base, words)
            cases.append(case)
            details.append(detail)
            print(f"{module}: offline replay consistent; {detail['generated_replay']['rows']} rows, "
                  f"{detail['generated_replay']['cuts']} cuts", flush=True)
        except Obstruction as exc:
            obstructions.append({"index": i, "source": pin, **exc.detail})
            print(f"{module}: OBSTRUCTION {exc.detail['reason']}", flush=True)
    cases.sort(key=lambda x: x["index"])
    details.sort(key=lambda x: x["index"])
    write_json(args.out / "cases.json", cases)
    write_json(args.out / "obstructions.json", obstructions)
    receipt = {
        "schema": "e107-copy33-bounded373-offline-conversion-l8f5-v1",
        "session": SESSION,
        "status": "OFFLINE_REPLAY_CONSISTENT" if not obstructions else "OFFLINE_CONVERSION_OBSTRUCTED",
        "native_execution": False, "lean_checked": False, "stock_verdict": None,
        "registered_H2_proved": False, "root_proved": False,
        "scope": "Candidate data and deterministic Python arithmetic only; all original authors retain credit.",
        "source_manifest": identity(manifest_bytes),
        "canonical_root": {"repository": "tharunekam/math-work", "commit": ROOT_COMMIT,
                           "path": ROOT_PATH, **identity(root_bytes)},
        "canonical_data": data_pin,
        "converter": identity(Path(__file__).read_bytes()),
        "cases_file": identity((args.out / "cases.json").read_bytes()),
        "obstructions_file": identity((args.out / "obstructions.json").read_bytes()),
        "expected_indices": sorted(COPY_INDICES + [373]),
        "converted_indices": [c["index"] for c in cases],
        "overlap_with_parent_support_conversion": [60, 63, 905],
        "totals": {"cases": len(cases), "rows": sum(x["generated_replay"]["rows"] for x in details),
                   "cuts": sum(x["generated_replay"]["cuts"] for x in details),
                   "chunks": sum(len(x["chunks"]) for x in cases),
                   "blocks": sum(len(x["blocks"]) for x in cases),
                   "obstructions": len(obstructions)},
        "cases": details,
    }
    write_json(args.out / "conversion-receipt.json", receipt)
    print(json.dumps({"status": receipt["status"], **receipt["totals"]}, sort_keys=True))
    return 0 if not obstructions else 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Obstruction, OSError, ValueError) as exc:
        detail = exc.detail if isinstance(exc, Obstruction) else {"reason": str(exc)}
        print(json.dumps({"status": "INPUT_OR_CONVERSION_FAILURE", **detail}, sort_keys=True), file=sys.stderr)
        sys.exit(1)
