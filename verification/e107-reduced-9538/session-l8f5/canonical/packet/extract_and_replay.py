#!/usr/bin/env python3
"""Source-bound preparation, not a Lean proof or a stock acceptance receipt.

Session sess-20261211-2248-l8f5. Original A639/B95b/3823/7759 and earlier
certificate and mathematics authors retain credit. The final Lean checks must
recompute every equality using the genuine canonical trace API.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
REF = HERE / "reference"
ROOT_SOURCE = HERE.parent / "child/reference/accepted-r2.original.lean"
ROOT_SHA = "0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39"
START = 9552
TAUT = (1, 1)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def nats(text: str) -> list[int]:
    assert re.fullmatch(r"[\s,0-9a-fx]*", text), "unexpected list syntax"
    return [int(s, 0) for s in re.findall(r"0x[0-9a-f]+|[0-9]+", text)]


def mask(lits: list[int]) -> tuple[int, int]:
    p = n = 0
    for lit in lits:
        if lit % 2 == 0:
            p |= 1 << (lit // 2)
        else:
            n |= 1 << (lit // 2)
    return p, n


def base_and_units() -> tuple[list[tuple[int, int]], list[list[int]]]:
    raw = ROOT_SOURCE.read_bytes()
    assert sha(raw) == ROOT_SHA
    text = raw.decode()
    packed = int(re.search(r"private def packed : Nat := (0x[0-9a-f]+)", text)[1], 0)
    words = nats(re.search(r"namespace E107Copy91.*?private def validWords : Array Nat := #\[([^\]]*)\]", text, re.S)[1])
    assert len(words) == 990
    base = []
    for j in range(9538):
        z = (packed >> (38 * j)) & 274877906943
        base.append(mask([(z >> shift) & 4095 for shift in (2, 14, 26)][:z % 4]))
    vs = [1,106,197,275,341,396,441,477,505,526,541,551,557,560]
    units = [[2 * v + (0 if word & (1 << b) else 1) for b, v in enumerate(vs)] for word in words]
    return base, units


def chunks_of(text: str, symbol: str) -> list[dict]:
    pat = rf"private def {re.escape(symbol)} : Chunks := fun j =>\n(.*?)(?=\n\n)"
    m = re.search(pat, text, re.S)
    assert m, symbol
    body = m[1]
    parts = re.findall(r"if j = (\d+) then \((0x[0-9a-f]+), (0x[0-9a-f]+)\) else", body)
    assert parts and body.strip().endswith("(0, 0)"), symbol
    residue = re.sub(r"if j = \d+ then \(0x[0-9a-f]+, 0x[0-9a-f]+\) else", "", body)
    assert residue.strip() == "(0, 0)", symbol
    indices = [int(a) for a, _, _ in parts]
    assert indices == list(range(len(indices))), (symbol, indices)
    return [{"index": int(a), "offsets": b, "literals": c} for a, b, c in parts]


def blocks_of(text: str, index: int) -> list[list[str]]:
    found = re.findall(rf"private def block{index}_(\d+) : List Nat := \[(.*?)\]", text, re.S)
    assert [int(a) for a, _ in found] == list(range(len(found))) and found, index
    return [[hex(n) for n in nats(body)] for _, body in found]


def predicted(chunks: list[dict], row: int) -> tuple[int, int]:
    if row // 64 >= len(chunks):
        offsets = literals = 0
    else:
        c = chunks[row // 64]
        assert c["index"] == row // 64
        offsets, literals = int(c["offsets"], 0), int(c["literals"], 0)
    pos = (offsets >> (12 * (row % 64))) & 4095
    z = literals >> (12 * pos)
    vals = []
    for _ in range(128):
        w = z & 4095
        if w == 0:
            break
        vals.append(w - 1)
        z >>= 12
    return mask(vals)


def combine(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    m = a[0] & b[1]
    if m == 0:
        a, b = b, a
        m = a[0] & b[1]
    if m == 0 or (m & (m - 1)) != 0:
        return a
    return (a[0] ^ m) | b[0], a[1] | (b[1] ^ m)


def decode_word(z: int) -> list[int]:
    parents = [z & 16383]
    count = (z >> 14) & 511
    z >>= 23
    for _ in range(count):
        parents.append(z & 16383)
        z >>= 14
    assert z == 0, "noncanonical trailing word bits"
    return parents


def encode_word(parents: list[int]) -> int:
    assert parents and len(parents) <= 512 and all(0 <= p < 16384 for p in parents)
    z = parents[0] | ((len(parents) - 1) << 14)
    for j, p in enumerate(parents[1:]):
        z |= p << (23 + 14 * j)
    return z


def replay(case: dict, base: list[tuple[int, int]], units: list[int]) -> dict:
    predictions = []
    count = sum(map(len, case["blocks"]))
    assert 0 < count and START + count <= 16383
    original_unit_db = [mask([u]) for u in units]
    for block in case["blocks"]:
        for word in block:
            k = START + len(predictions)
            def read(p: int) -> tuple[int, int]:
                if p >= k:
                    return TAUT
                if p < 9538:
                    return base[p]
                if p < START:
                    return original_unit_db[p - 9538] if p - 9538 < len(units) else TAUT
                return predictions[p - START]
            parents = decode_word(int(word, 0))
            acc = read(parents[0])
            for p in parents[1:]:
                acc = combine(acc, read(p))
            wanted = predicted(case["chunks"], len(predictions))
            assert acc == wanted, (case["index"], k, "predicted clause mismatch")
            predictions.append(wanted)
    assert predictions[-1] == (0, 0), (case["index"], "final clause is nonempty")
    return {"index": case["index"], "checked_trace_words": len(predictions), "final_empty_id": START + len(predictions) - 1}


def remap_support(case: dict, original_units: list[int], target_units: list[int], target: int) -> dict:
    assert all(u in target_units for u in original_units)
    mappings = {9538 + k: 9538 + target_units.index(u) for k, u in enumerate(original_units)}
    mappings.update({k: 16383 for k in range(9538 + len(original_units), START)})
    blocks = [[hex(encode_word([mappings.get(p, p) for p in decode_word(int(w, 0))])) for w in b] for b in case["blocks"]]
    return {**case, "index": target, "blocks": blocks,
            "transformations": [{"kind": "subset_unit_parent_remap", "original_unit_literals": original_units,
                                  "target_unit_literals": target_units,
                                  "parent_id_map": {str(k): v for k, v in mappings.items()},
                                  "predicted_tables_unchanged": True}]}


def main() -> None:
    manifest = json.loads((HERE / "inputs.json").read_text())
    base, units = base_and_units()
    selected = [m for m in manifest["modules"] if m["module"].startswith("E107SupportBatchA639") or m["module"] in {"E107SupportShortA639", "E107MaskSampleA639"}]
    cases, audit = {}, []
    original_support_checks = []
    overlapping_support_templates = []
    for m in selected:
        data = (REF / (m["module"] + ".lean")).read_bytes()
        assert sha(data) == m["sha256"] and len(data) == m["bytes"]
        source = data.decode()
        provenance = {k: m[k] for k in ("module", "path", "snapshot_commit", "sha256", "git_blob", "bytes")}
        numbers = [int(n) for n in re.findall(r"private def table(\d+) : Chunks", source)]
        assert numbers and len(numbers) == len(set(numbers))
        for i in numbers:
            case = {"index": i, "chunks": chunks_of(source, f"table{i}"), "blocks": blocks_of(source, i), "provenance": {**provenance, "template_index": i}, "transformations": []}
            if m["module"] != "E107SupportShortA639":
                assert i not in cases, i
                audit.append(replay(case, base, units[i]))
                cases[i] = case
            else:
                us = nats(re.search(rf"private def us{i} : List Nat := \[(.*?)\]", source, re.S)[1])
                ids = nats(re.search(rf"private def ids{i} : List Nat := \[(.*?)\]", source, re.S)[1])
                original_support_checks.append(replay(case, base, us))
                for target in ids:
                    mapped = remap_support(case, us, units[target], target)
                    check = replay(mapped, base, units[target])
                    if target in cases:
                        overlapping_support_templates.append({"index": target, "retained_provenance": cases[target]["provenance"], "alternate_provenance": mapped["provenance"], "alternate_check": check})
                    else:
                        audit.append(check)
                        cases[target] = mapped
    expected = set(range(990)) - {10,12,27,33,45,49,53,57,114,170,174,194,203,207,208,339,373,504,525,543,567,568,569,579,825,890,894,921,928,954,984}
    assert set(cases) == expected, (sorted(expected - set(cases)), sorted(set(cases) - expected))
    result = {"schema": "e107-canonical-trace-data-v1", "session": "sess-20261211-2248-l8f5", "status": "PYTHON_DIAGNOSTIC_REPLAY_ONLY", "native_lean_checked": False, "stock_checked": False,
              "root_source_sha256": ROOT_SHA, "cases": [cases[k] for k in sorted(cases)]}
    data = (json.dumps(result, separators=(",", ":")) + "\n").encode()
    (HERE / "residual-support-traces.json").write_bytes(data)
    receipt = {"session": result["session"], "scope": "offline data preparation only; all Lean checks remain required", "trace_data_bytes": len(data), "trace_data_sha256": sha(data), "case_count": len(cases), "trace_word_count": sum(a["checked_trace_words"] for a in audit), "original_support_templates": len(original_support_checks), "original_support_checks": original_support_checks, "overlapping_support_templates": overlapping_support_templates, "cases": audit}
    (HERE / "residual-support-diagnostic.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k not in {"cases", "original_support_checks", "overlapping_support_templates"}}, indent=2))


if __name__ == "__main__":
    main()
