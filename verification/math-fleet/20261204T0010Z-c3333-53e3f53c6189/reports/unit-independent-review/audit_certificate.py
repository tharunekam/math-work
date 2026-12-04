#!/usr/bin/env python3
"""Independent source mapping, actual Lean-table decoding and RUP replay.

This reads the generated Lean text directly. It does not import or execute the
generator, alter any source, invoke SAT search, or claim Lean compilation.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
UNIT = HERE.parent
ROOT = UNIT.parent


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def read_cnf(path):
    lines = Path(path).read_text().splitlines()
    head = lines[0].split()
    assert head[:2] == ["p", "cnf"]
    count = int(head[3])
    clauses = []
    for line in lines[1:]:
        ints = list(map(int, line.split()))
        assert ints.pop() == 0 and 0 not in ints
        clauses.append(ints)
    assert len(clauses) == count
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
        tag = tokens[cursor+1]
        cursor += 2
        if tag == ".page":
            width, word = map(int, tokens[cursor:cursor+2])
            cursor += 2
            assert width >= 1 and word >= 0 and word.bit_length() <= 8*width
            result = ("page", width, word)
        else:
            assert tag == ".fork"
            result = ("fork", node(), node())
        assert tokens[cursor] == ")"
        cursor += 1
        return result
    tree = node()
    assert cursor == len(tokens)
    # Independently recover page positions by bit weights, rather than using
    # the generator's recursive fetch function.
    pages = {}
    def place(tree, page_offset, bit_weight):
        if tree[0] == "page":
            assert page_offset not in pages
            pages[page_offset] = tree[1:]
        else:
            place(tree[1], page_offset, 2*bit_weight)
            place(tree[2], page_offset+bit_weight, 2*bit_weight)
    place(tree, 0, 1)
    assert set(pages) == set(range(len(pages)))
    words = []
    for page in range(len(pages)):
        width, data = pages[page]
        for offset in range(8):
            words.append((data // (2 ** (width*offset))) % (2 ** width))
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
        value = literal < 0  # the goal literal is assumed false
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


def main():
    tracked = {
        "generator":ROOT / "build_unit446_lean.py",
        "certificate":UNIT / "lifted-certificate.json",
        "lean":UNIT / "Unit446Review.lean",
        "component":ROOT / "Component35Review.lean",
        "rup_dependency":ROOT / "a214294-review/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/Rup35.lean",
        "local_input":ROOT / "c3333-unit-review/sw-local-assumed.cnf",
        "global_input":ROOT / "c3333-replay/complete-c3333.cnf",
        "external_cnf":UNIT / "unit-base-plus-446.cnf",
        "external_drat":UNIT / "lifted-unit.drat",
    }
    hashes = {name:digest(path) for name, path in tracked.items()}
    assert hashes["lean"] == "48d774771a7da8ae54538ae9701ae6b0f0455a4c956aab7106dbfd3445b8e3d2"
    assert hashes["local_input"] == "0e34bc39b17bb0d71e3f4c47d3928374c93c362c2cc5930b6d423e7e3c177fae"
    assert hashes["global_input"] == "83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a"
    certificate = json.loads(tracked["certificate"].read_text())
    old_steps = json.loads((UNIT / "positive-steps.json").read_text())
    rebuilt = json.loads((ROOT / "c3333-unit-review/reconstruction-result.json").read_text())
    nv, initial = read_cnf(tracked["local_input"])
    assert nv == 13104 and len(initial) == 55266
    assumptions = [-313,-315,-316,-317,-319,-320,-445,446,-449]
    assert certificate["assumptions_discharged"] == assumptions
    assert initial[-9:] == [[literal] for literal in assumptions]
    sources = certificate["input_sources"]
    inputs = certificate["inputs"]
    assert certificate["input_count"] == len(inputs) == len(sources) == 1097
    collision_ids = {s["original_clause_id"] for s in sources if s["kind"] == "global_collision"}
    actual_collisions = {}
    with tracked["global_input"].open() as stream:
        next(stream)
        for index, line in enumerate(stream, 1):
            if index in collision_ids:
                values = list(map(int, line.split()))
                assert values.pop() == 0
                actual_collisions[index] = values
    mapping = {}
    normalizations = []
    local_count = 0
    collision_indices = []
    for new_index, (source, actual) in enumerate(zip(sources, inputs)):
        old_index = source["original_clause_id"]
        assert source["normalization"] == "remove duplicate literal occurrences only"
        if source["kind"] == "local_input":
            assert 1 <= old_index <= 55257
            expected = initial[old_index-1]
            assert old_index not in mapping
            mapping[old_index] = new_index
            local_count += 1
        else:
            assert source["kind"] == "global_collision"
            expected = actual_collisions[old_index]
            collision_indices.append(new_index)
        assert actual == distinct(expected)
        if actual != expected:
            normalizations.append({"new_index":new_index,"original_clause_id":old_index,
                                   "original_literals":len(expected),"normalized_literals":len(actual)})
    assert local_count == 1089 and len(collision_indices) == 8
    assert not any(source["kind"] == "local_input" and source["original_clause_id"] >= 55258 for source in sources)
    assert [-446] not in inputs
    derived = certificate["derived"]
    assert certificate["derived_count"] == len(derived) == 53
    full_database = list(inputs)
    full_hints = [[] for _ in inputs]
    removed_unit_hint_count = 0
    for old, actual in zip(old_steps, derived[:45]):
        assert actual["kind"] == "assumption_discharge"
        assert actual["original_id"] == old["id"]
        expected_clause = distinct(old["clause"] + [-x for x in assumptions])
        expected_hints = [mapping[h] for h in old["hints"] if not 55258 <= h <= 55266]
        removed = [h for h in old["hints"] if 55258 <= h <= 55266]
        assert actual["clause"] == expected_clause and actual["hints"] == expected_hints
        assert actual["removed_assumption_hints"] == removed
        assert actual["new_zero_based_id"] == len(full_database)
        assert not any(-literal in expected_clause for literal in expected_clause)
        mapping[old["id"]] = len(full_database)
        full_database.append(expected_clause)
        full_hints.append(expected_hints)
        removed_unit_hint_count += len(removed)
    assert set(full_database[-1]) == {-x for x in assumptions}
    for k, (actual, resolution) in enumerate(zip(derived[45:], rebuilt["resolution_steps"])):
        assert actual["kind"] == "collision_resolution"
        assert actual["new_zero_based_id"] == len(full_database)
        assert actual["global_collision_clause_id"] == resolution["global_input_clause_id"]
        assert actual["hints"] == [len(full_database)-1, collision_indices[k]]
        assert set(full_database[-1]) == set(resolution["antecedent"])
        assert actual["clause"] == distinct(resolution["resolvent"])
        full_database.append(actual["clause"])
        full_hints.append(actual["hints"])
    assert len(full_database) == 1150 and full_database[-1] == [-446]
    lean = tracked["lean"].read_text()
    declarations = {}
    for name in ("clauseTable", "hintTable"):
        match = re.search(r"^def " + name + r" : Table := (.+)$", lean, re.M)
        assert match
        declarations[name] = parse_table(match.group(1))
    clause_words, clause_pages = declarations["clauseTable"]
    hint_words, hint_pages = declarations["hintTable"]
    decoded_database = []
    decoded_hints = []
    for index in range(1150):
        codes = unpack_record(clause_words[index], 16)
        row = []
        for code in codes:
            variable = code // 2
            assert 1 <= variable <= 13104
            row.append(variable if code % 2 == 1 else -variable)
        decoded_database.append(row)
        decoded_hints.append(unpack_record(hint_words[index], 24))
    assert decoded_database == full_database
    assert decoded_hints == full_hints
    assert all(word == 0 for word in clause_words[1150:])
    assert all(word == 0 for word in hint_words[1150:])
    for index in range(1097, 1150):
        assert replay_rup(decoded_database, decoded_database[index], decoded_hints[index], index), index
    cnf_nv, check_inputs = read_cnf(tracked["external_cnf"])
    assert cnf_nv == 13104 and check_inputs == inputs + [[446]]
    drat_rows = []
    for line in tracked["external_drat"].read_text().splitlines():
        values = list(map(int, line.split()))
        assert values.pop() == 0
        drat_rows.append(values)
    assert drat_rows == decoded_database[1097:] + [[]]
    for name, path in tracked.items():
        assert digest(path) == hashes[name], name
    result = {
        "status":"INDEPENDENT_MAPPING_PACKED_TABLE_AND_RUP_REVIEW_PASS",
        "reviewed_utc":datetime.now(timezone.utc).isoformat(),
        "source_hashes":hashes,"paths":{name:str(path) for name,path in tracked.items()},
        "local_input_clauses":1089,"global_collision_clauses":8,
        "assumption_units_retained_as_premises":0,"target_unit_retained_as_premise":False,
        "assumption_discharge_steps":45,"resolution_steps":8,"checked_rup_steps":53,
        "removed_assumption_hint_occurrences":removed_unit_hint_count,
        "literal_duplicate_normalizations":normalizations,
        "actual_lean_table_records_decoded":1150,
        "clause_table_pages":clause_pages,"hint_table_pages":hint_pages,
        "literal_encoding":"2*variable + 1 for positive; 2*variable for negative; decoded variable is not shifted",
        "clause_indexing":"Zero-based concrete database; every hint is strictly below the derived clause index",
        "final_database_index":1149,"final_clause":[-446],
        "final_lean_literal":[446,False],
        "packed_tables_match_actual_external_checker_input":True,
        "generator_executed_by_review":False,"sources_modified":False,
        "new_sat_search_performed":False,"kernel_checked":False,"official_checked":False,
        "required_fixes_found":[],
        "scope":"Independent finite-data mapping and valuation-based positive-RUP replay of the actual generated Lean tables. External drat-trim result is separate. Lean remains prepared/uncompiled, and physical/canonical premise semantics remain outside this result."
    }
    (HERE / "certificate-audit.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status":result["status"],"checked_rup_steps":53,
                      "decoded_records":1150,"normalizations":len(normalizations),
                      "removed_unit_hint_occurrences":removed_unit_hint_count,
                      "kernel_checked":False}))


if __name__ == "__main__":
    main()
