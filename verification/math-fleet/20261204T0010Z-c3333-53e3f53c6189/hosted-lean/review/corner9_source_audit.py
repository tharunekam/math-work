#!/usr/bin/env python3
"""Offline review of actual Corner9 Lean tables, with no generator execution.

The table parser and valuation-based RUP replay are adapted from the independently
saved c3333-unit-lean/independent-review/audit_certificate.py, SHA256
69fe55321f48dedb7a7bc4982371ec56e242408a279c212cea1e56f1f7908921.
All proof data are read from the literal Lean source and compared with the raw
CNF/LRAT and saved compact exports. This is not a Lean compiler or kernel check.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.set_int_max_str_digits(0)
sys.dont_write_bytecode = True
EXPECTED_LEAN_SHA256 = "6a63ecba93427e9a568b1f8e7dbf63acc50a124ce3ffa67ecbe5f5f6228c288f"
EXPECTED_RUP_SHA256 = "8621b695e471906b808ef2d940787be617c2817d544ffa9b672a2e10adced2f4"
SAVED_DECODER_SHA256 = "69fe55321f48dedb7a7bc4982371ec56e242408a279c212cea1e56f1f7908921"


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def read_cnf(path):
    lines = Path(path).read_text().splitlines()
    head = lines[0].split()
    assert head[:2] == ["p", "cnf"]
    clauses = []
    for line in lines[1:]:
        values = list(map(int, line.split()))
        assert values.pop() == 0 and 0 not in values
        clauses.append(values)
    assert len(clauses) == int(head[3])
    return int(head[2]), clauses


def distinct(values):
    return [value for index, value in enumerate(values) if value not in values[:index]]


def parse_table(expression):
    lexer = re.compile(r"\(|\)|\.page|\.fork|[0-9]+")
    tokens = []
    end = 0
    for match in lexer.finditer(expression):
        assert not expression[end:match.start()].strip()
        tokens.append(match.group())
        end = match.end()
    assert not expression[end:].strip()
    cursor = 0

    def node():
        nonlocal cursor
        assert tokens[cursor] == "("
        tag = tokens[cursor + 1]
        cursor += 2
        if tag == ".page":
            width, word = map(int, tokens[cursor:cursor + 2])
            cursor += 2
            assert width >= 1 and word >= 0 and word.bit_length() <= 8 * width
            result = ("page", width, word)
        else:
            assert tag == ".fork"
            result = ("fork", node(), node())
        assert tokens[cursor] == ")"
        cursor += 1
        return result

    tree = node()
    assert cursor == len(tokens)
    pages = {}

    # Recover bit-weighted page positions, rather than copying generator fetch.
    def place(tree, page_offset, bit_weight):
        if tree[0] == "page":
            assert page_offset not in pages
            pages[page_offset] = tree[1:]
        else:
            place(tree[1], page_offset, 2 * bit_weight)
            place(tree[2], page_offset + bit_weight, 2 * bit_weight)

    place(tree, 0, 1)
    assert set(pages) == set(range(len(pages)))
    words = []
    for page in range(len(pages)):
        width, data = pages[page]
        for offset in range(8):
            words.append((data // (2 ** (width * offset))) % (2 ** width))
    return words, len(pages)


def unpack_record(word, field_width):
    length = word % 65536
    payload = word // 65536
    fields = []
    for _ in range(length):
        fields.append(payload % (2 ** field_width))
        payload //= 2 ** field_width
    assert payload == 0
    return fields


def replay_rup(database, goal, hints, limit):
    assignment = {}
    for literal in goal:
        value = literal < 0
        assert abs(literal) not in assignment or assignment[abs(literal)] == value
        assignment[abs(literal)] = value
    for hint in hints:
        assert 0 <= hint < limit
        remaining = [literal for literal in database[hint]
                     if abs(literal) not in assignment
                     or assignment[abs(literal)] == (literal > 0)]
        if not remaining:
            return True
        if len(remaining) != 1:
            return False
        literal = remaining[0]
        value = literal > 0
        assert abs(literal) not in assignment or assignment[abs(literal)] == value
        assignment[abs(literal)] = value
    return False


def review(corner, packet):
    paths = {
        "lean": packet / "derived/Corner9Review.lean",
        "original_lean": corner / "Corner9Review.lean",
        "rup_dependency": packet / "derived/Rup35.lean",
        "certificate": corner / "lean-certificate.json",
        "original_cnf": corner / "corner9-proof.cnf",
        "original_lrat": corner / "corner9-proof.lrat",
        "compact_cnf": corner / "lean-input-core.cnf",
        "compact_drat": corner / "lean-derived.drat",
        "preparation_receipt": corner / "lean-preparation.json",
        "external_check_receipt": corner / "export-check-receipt.json",
        "review_script": Path(__file__).resolve(),
    }
    hashes = {name: digest(path) for name, path in paths.items()}
    assert hashes["lean"] == hashes["original_lean"] == EXPECTED_LEAN_SHA256
    assert hashes["rup_dependency"] == EXPECTED_RUP_SHA256
    assert hashes["original_cnf"] == "10549d99ee8ec8125776c842fd728202fc1792b1b194df9759b035fbd15beb08"
    assert hashes["original_lrat"] == "04730856637b62288472e546524632d1990a4d322fc5be788569502c2953e040"
    certificate = json.loads(paths["certificate"].read_text())
    text = paths["lean"].read_text()
    initial_count = int(re.search(r"^def initialCount : Nat := (\d+)$", text, re.M).group(1))
    derived_count = int(re.search(r"^def derivedCount : Nat := (\d+)$", text, re.M).group(1))
    assert initial_count == certificate["input_count"] == 1243
    assert derived_count == certificate["derived_count"] == 360
    total = initial_count + derived_count
    clause_words, clause_pages = parse_table(re.search(r"^def clauseTable : Table := (.*)$", text, re.M).group(1))
    hint_words, hint_pages = parse_table(re.search(r"^def hintTable : Table := (.*)$", text, re.M).group(1))
    assert len(clause_words) >= total and len(hint_words) >= total
    assert all(word == 0 for word in clause_words[total:])
    assert all(word == 0 for word in hint_words[total:])
    database = []
    for word in clause_words[:total]:
        fields = unpack_record(word, 16)
        assert all(field >= 2 for field in fields)
        database.append([field // 2 if field % 2 else -(field // 2) for field in fields])
    trace = [unpack_record(word, 24) for word in hint_words[:total]]
    assert database[:initial_count] == certificate["inputs"]
    assert all(not hints for hints in trace[:initial_count])
    assert certificate["extra_premises"] == []
    nvars, original = read_cnf(paths["original_cnf"])
    assert nvars == certificate["original_variables"]
    assert len(original) == certificate["original_input_count"]
    used = certificate["original_input_ids"]
    assert used == sorted(set(used)) and len(used) == initial_count
    normalizations = []
    for old, actual in zip(used, database[:initial_count]):
        assert 1 <= old <= len(original)
        assert actual == distinct(original[old - 1])
        if actual != original[old - 1]:
            normalizations.append(old)

    # Bind the compact data to the original positive LRAT additions and hints.
    old_steps = []
    live = set(range(1, len(original) + 1))
    seen = set(live)
    last_id = len(original)
    deletion_lines = 0
    for line in paths["original_lrat"].read_text().splitlines():
        tokens = line.split()
        identifier = int(tokens[0])
        if tokens[1] == "d":
            deleted = list(map(int, tokens[2:]))
            assert deleted.pop() == 0 and all(value > 0 for value in deleted)
            live.difference_update(deleted)
            deletion_lines += 1
            continue
        values = list(map(int, tokens[1:]))
        split = values.index(0)
        clause, hints = values[:split], values[split + 1:]
        assert hints.pop() == 0
        assert identifier > last_id and identifier not in seen
        assert all(0 < hint < identifier and hint in live for hint in hints)
        assert all(0 < abs(literal) <= nvars for literal in clause)
        old_steps.append((identifier, clause, hints))
        seen.add(identifier)
        live.add(identifier)
        last_id = identifier
    assert len(old_steps) == derived_count
    assert used == sorted({hint for _, _, hints in old_steps for hint in hints if hint <= len(original)})
    mapping = {old: new for new, old in enumerate(used)}
    assert len(certificate["derived"]) == derived_count
    for index, ((old, clause, old_hints), row) in enumerate(zip(old_steps, certificate["derived"]), initial_count):
        assert row["source_id"] == old and row["new_zero_based_id"] == index
        assert row["clause"] == database[index] == distinct(clause)
        assert row["hints"] == trace[index] == [mapping[hint] for hint in old_hints]
        assert replay_rup(database, database[index], trace[index], index)
        mapping[old] = index
    assert database[-1] == certificate["final_clause"] == []
    assert sum(not clause for clause in database[initial_count:]) == 1
    compact_vars, compact_inputs = read_cnf(paths["compact_cnf"])
    assert compact_vars == nvars and compact_inputs == database[:initial_count]
    drat_clauses = []
    for line in paths["compact_drat"].read_text().splitlines():
        clause = list(map(int, line.split()))
        assert clause.pop() == 0 and 0 not in clause
        drat_clauses.append(clause)
    assert drat_clauses == database[initial_count:]
    external = json.loads(paths["external_check_receipt"].read_text())
    assert external["input_sha256"] == hashes["compact_cnf"]
    assert external["proof_sha256"] == hashes["compact_drat"]
    assert external["exit_code"] == 0 and external["unmodified_external_checker_passed"] is True
    prep = json.loads(paths["preparation_receipt"].read_text())
    assert prep["source_sha256"] == hashes["lean"]
    assert prep["initial_clauses"] == initial_count and prep["derived_steps"] == derived_count
    assert prep["kernel_checked"] is False and external["kernel_checked"] is False
    return {
        "status": "INDEPENDENT_ACTUAL_LEAN_TABLE_AND_POSITIVE_RUP_REVIEW_PASS",
        "reviewed_utc": datetime.now(timezone.utc).isoformat(),
        "source_hashes": hashes,
        "saved_independent_decoder_sha256": SAVED_DECODER_SHA256,
        "initial_clauses": initial_count,
        "derived_steps": derived_count,
        "all_input_clauses_mapped_to_original": True,
        "extra_premises": [],
        "literal_duplicate_normalized_input_ids": normalizations,
        "original_lrat_id_liveness_checked": True,
        "original_lrat_deletion_lines": deletion_lines,
        "actual_lean_table_records_decoded": total,
        "clause_table_pages": clause_pages,
        "hint_table_pages": hint_pages,
        "zero_padding_verified": True,
        "total_hints": sum(map(len, trace)),
        "max_hints_per_step": max(map(len, trace)),
        "max_clause_literals": max(map(len, database)),
        "max_variable": max(abs(literal) for clause in database for literal in clause),
        "final_database_index": total - 1,
        "final_clause": [],
        "compact_external_checker_input_matches_decoded_lean": True,
        "existing_external_check_receipt_hash_binding_verified": True,
        "new_external_checker_run": False,
        "generator_executed_by_review": False,
        "sources_modified": False,
        "new_sat_search_performed": False,
        "network_access_performed": False,
        "kernel_checked": False,
        "official_checked": False,
        "full_root_accepted": False,
        "required_source_fixes_found": [],
        "scope": "Conditional finite-CNF refutation data only. Actual Lean compilation, strict axiom reports and physical-to-CNF interpretation are separate outstanding gates.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corner", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = review(args.corner.resolve(), args.packet.resolve())
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
