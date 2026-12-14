#!/usr/bin/env python3
"""Reversible BPE representation of the verified conditional H3 prefix; no Lean verdict."""
import argparse
import hashlib
import json
import re
from pathlib import Path

SESSION = "sess-20261214-0606-b3e8"
EXPECTED = {
  "pruned": {
    "bytes": 465215,
    "sha256": "da29b344783783c9d9b5724b254ddf9e5347bf2a8c2add9ca3c79ba895e27829",
    "git_blob": "e09a5604247a01fb247f96556a6fc6f68c1eef11"
  },
  "base": {
    "bytes": 485623,
    "sha256": "3a40781b5f0cdc4f60033205eac76d8c7d4a74563ce6867173dc40263bc7b8fe",
    "git_blob": "b352d97aa02d75ed5c4022551438035499c3a7bb"
  },
  "pruning_delta": {
    "bytes": 35914,
    "sha256": "d565786eeb4d539eed7107b806dabf865c651c277be3fdd9ab8c78c11db3367a",
    "git_blob": "f8a3a8b602060f9328d2ccad3120b1eddbfea5f0"
  },
  "original": {
    "bytes": 497795,
    "sha256": "7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613",
    "git_blob": "8f690ba8a34af414d2b38a0914639c00fdacd6bc"
  },
  "core": {
    "git_blob": "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965",
    "bytes": 350975,
    "sha256": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
  },
  "helpers": {
    "git_blob": "3ba56d287e9309a21af20f82983e90f38a411521",
    "bytes": 5268,
    "sha256": "0effe0eb597074ab306008a248b3afbde22ae74fd41f5d8636b0ca3ad6d0d142"
  },
  "tables": {
    "git_blob": "477e82cfb65b6817a0ac30244247fc51731200f9",
    "bytes": 149801,
    "sha256": "ba989f0fba9dd25eaea52a64d9f1065775ecb008a6a8d6ca1c4bd67d6fbe0679"
  }
}
OUTPUT_SHA256 = "cfeeafc2b372e699ceeab3a4d7b8b8e78418d97a7b9336b8442cdcb9fedd7c9d"
NAMES = ["ordinary" + str(i) for i in range(22)] + ["sixHoles0", "sixHoles1"]
COUNTS = [40] * 21 + [9, 40, 33]
TABLE = re.compile(r"(?m)^(def\s+(ordinary\d+|sixHoles\d+)\s*:\s*List Nat\s*:=\s*\[)([^\]]*)(\])")
OLD_NAMESPACE = "E1052H3B3e8.NumericSuffix"
NEW_NAMESPACE = "E1052H3B3e8.NumericPacking"
OLD_OPEN = "open " + OLD_NAMESPACE + "\n"
NEW_OPEN = "open " + NEW_NAMESPACE + "\n"
NOTE = ("/- Exact natural-number certificate representation: sess-20261214-0606-b3e8.\n"
        "Original certificates retain their authorship. The decoder uses only\n"
        "natural-number arithmetic and structural recursion. -/\n")
OLD_NOTE = "/- Exact certificate-value factoring: sess-20261214-0606-b3e8.\n"
OLD_BLOCK_BYTES = 2353
OLD_BLOCK_SHA256 = "ee29c75ca8e89807c025259a84634c26906a71bb41eba99d0176a0f0dd64a8c8"
SOURCE_CAP_BYTES = 524288

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def metadata(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}

def bound(data, role):
    need(metadata(data) == EXPECTED[role], "immutable input: " + role)
    text = data.decode("utf-8")
    need(text.encode("utf-8") == data, "UTF-8 roundtrip: " + role)
    return text

def matches(text):
    result = list(TABLE.finditer(text))
    need([m[2] for m in result] == NAMES, "exact 24 table names and source order")
    for m, count in zip(result, COUNTS):
        need(len(cells(m[3])) == count, "original table partition: " + m[2])
    return result

def cells(body):
    return [c.strip() for c in body.split(",") if c.strip()]

def replace_bodies(text, bodies):
    need(set(bodies) == set(NAMES), "complete body map")
    matches(text)
    result = TABLE.sub(lambda m: m[1] + bodies[m[2]] + m[4], text)
    matches(result)
    return result

def block(text):
    need(text.count(OLD_NOTE) == 1, "one owned old representation insertion")
    begin = text.index(OLD_NOTE)
    ending = "end " + OLD_NAMESPACE + "\n\n"
    end = text.index(ending, begin) + len(ending)
    result = text[begin:end]
    need(len(result.encode()) == OLD_BLOCK_BYTES and sha(result.encode()) == OLD_BLOCK_SHA256,
         "exact old representation insertion")
    need(text.count(OLD_OPEN) == 1, "one old local open")
    return result

def helper_insertion(module):
    header = "namespace " + NEW_NAMESPACE + "\n"
    need(module.count(header) == 1 and module.endswith("end " + NEW_NAMESPACE + "\n"),
         "exact helper namespace boundaries")
    body = module[module.index(header):]
    need(re.findall(r"(?m)^def\s+(\w+)", body) == ["unpack", "d"],
         "two pure helper definitions only")
    need(not re.search(r"(?m)^(?:import|set_option|axiom|unsafe|macro|elab)\b", body),
         "no helper import or option leakage")
    return NOTE + body + "\n"

def dictionary(module):
    found = re.findall(
        r"let z := \((0x[0-9a-f]+) >>> \(36 \* \(code % 512\)\)\) % 0x1000000000",
        module)
    need(len(found) == 1, "one exact packed Nat dictionary")
    packed = int(found[0], 16)
    entries = []
    for index in range(512):
        word = (packed >> (36 * index)) & ((1 << 36) - 1)
        digits = word & 15
        value = word >> 4
        need(1 <= digits <= 8 and value < (1 << (4 * digits)),
             "bounded dictionary entry " + str(index))
        entries.append((digits, value))
    need(packed >> (36 * 512) == 0, "exact dictionary width")
    return entries

def decode(expression, entries):
    found = re.fullmatch(r"d (0x[0-9a-f]+)", expression)
    need(found is not None, "only the bound Nat decoder applied to hexadecimal Nat literals")
    code = int(found[1], 16)
    need(code > 1, "nonempty encoded certificate")
    value, shift, steps = 0, 0, 0
    fuel = code.bit_length()
    while code > 1:
        digits, part = entries[code & 511]
        value += part << shift
        shift += 4 * digits
        code >>= 9
        steps += 1
        need(steps <= fuel, "structural decoder fuel is sufficient")
    need(code == 1, "exact leading sentinel")
    return value, steps

def restore_pruned(candidate, old, old_block, new_block):
    need(candidate.count(new_block) == 1 and candidate.count(NEW_OPEN) == 1,
         "unique inverse representation insertion")
    result = candidate.replace(new_block, old_block).replace(NEW_OPEN, OLD_OPEN)
    return replace_bodies(result, {m[2]: m[3] for m in matches(old)})

def restore_base(pruned, delta):
    data = pruned.encode("utf-8")
    need(delta["removed_declarations"] == 40 and len(delta["removals"]) == 40,
         "exact accepted pruning delta")
    for removal in reversed(delta["removals"]):
        inserted = removal["removed_text"].encode("utf-8")
        need(len(inserted) == removal["bytes"] and sha(inserted) == removal["sha256"],
             "bound removed declaration " + removal["name"])
        at = removal["candidate_byte_position_at_removal"]
        need(0 <= at <= len(data), "inverse pruning byte position")
        data = data[:at] + inserted + data[at:]
    return data.decode("utf-8")

def original_tables(text):
    result = {}
    for m in matches(text):
        values = cells(m[3])
        need(all(re.fullmatch(r"0x[0-9a-f]+", c) for c in values), "original literal table")
        need(m[3] == ",\n".join(hex(int(c, 16)) for c in values),
             "canonical original literal spacing")
        result[m[2]] = [int(c, 16) for c in values]
    return result

def mathematical_skeleton(text, representation, local_open):
    need(text.count(representation) == 1 and text.count(local_open) == 1,
         "unique normalization insertion")
    stripped = text.replace(representation, "").replace(local_open, "")
    matches(stripped)
    return TABLE.sub(lambda m: m[1] + "__TABLE_" + m[2] + "__" + m[4], stripped)

def build(raw):
    need(set(raw) == set(EXPECTED), "exact input roles")
    src = {role: bound(data, role) for role, data in raw.items()}
    old_block = block(src["pruned"])
    need(block(src["base"]) == old_block, "base and pruned representations agree")
    new_block = helper_insertion(src["helpers"])
    entries = dictionary(src["helpers"])
    original = original_tables(src["original"])
    need(original_tables(src["core"]) == original, "original prefix and numeric core tables agree")
    packed_matches = matches(src["tables"])
    bodies = {m[2]: ",".join(cells(m[3])) for m in packed_matches}
    decoded = {}
    rows = []
    for m in packed_matches:
        decoded[m[2]] = []
        for index, expression in enumerate(cells(m[3])):
            value, tokens = decode(expression, entries)
            need(value == original[m[2]][index], "exact original certificate: " + m[2] + "/" + str(index))
            decoded[m[2]].append(value)
            rows.append({"table": m[2], "index": index, "encoded_tokens": tokens,
                         "original_sha256": sha(hex(value).encode())})
    need(len(rows) == 922, "922 exact original values")
    candidate = replace_bodies(src["pruned"], bodies)
    candidate = candidate.replace(old_block, new_block).replace(OLD_OPEN, NEW_OPEN)
    need(not re.search(r"\b(?:NumericSuffix|c(?:[0-9]|1[0-9]|2[0-4]))\b", candidate),
         "no surviving references to superseded suffix helpers")
    need(mathematical_skeleton(candidate, new_block, NEW_OPEN) ==
         mathematical_skeleton(src["pruned"], old_block, OLD_OPEN),
         "every surviving original non-table byte is preserved")
    inverse_pruned = restore_pruned(candidate, src["pruned"], old_block, new_block)
    need(inverse_pruned == src["pruned"], "exact inverse to verified 465215-byte pruned prefix")
    inverse_base = restore_base(inverse_pruned, json.loads(src["pruning_delta"]))
    need(inverse_base == src["base"], "exact inverse to verified 485623-byte factored prefix")
    inverse_original = inverse_base.replace(old_block, "").replace(OLD_OPEN, "")
    inverse_original = replace_bodies(inverse_original, {
        name: ",\n".join(hex(n) for n in values) for name, values in decoded.items()})
    need(inverse_original == src["original"], "arithmetic and byte inverse to 497795-byte original prefix")
    registered = r"theorem registered_of_rows[\s\S]*?end WitegRejectedCover"
    rows_closed = r"def RowsClosed : Prop :=[\s\S]*?(?=theorem of_rows)"
    row_counts = r"theorem row_counts[^\n]*\n"
    for expression in [registered, rows_closed, row_counts]:
        left = re.findall(expression, src["pruned"])
        right = re.findall(expression, candidate)
        need(len(left) == len(right) == 1 and left == right, "original exact conditional declaration")
    data = candidate.encode("utf-8")
    need(sha(data) == OUTPUT_SHA256, "exact candidate output binding")
    need(len(data) < SOURCE_CAP_BYTES, "candidate source byte budget")
    manifest = {
        "schema": "e1052-pruned-packing-source-transform-v1", "session_id": SESSION,
        "status": "EXACT_SOURCE_AND_ARITHMETIC_INVERSES_CHECKED_LEAN_PENDING",
        "inputs": EXPECTED, "output": metadata(data),
        "verified_base_run": 49244597884, "verified_pruned_run": 49244598035,
        "verified_prefix_source_commit": "ab2c89cdaefefead0c0eb674a718757d1d0bbbfa",
        "new_scalar_identity_source_provenance":
            "Unchanged pure decoder and 922 scalar proofs from local milestone index 17799165d5652def594b3a323ec3baeb49a32f50; separate hosted numeric and complete prefix gates are required.",
        "table_count": 24, "literal_value_count": 922,
        "table_counts": dict(zip(NAMES, COUNTS)), "dictionary_entries": len(entries),
        "max_encoded_tokens": max(row["encoded_tokens"] for row in rows),
        "superseded_owned_helpers": 25, "introduced_pure_Nat_helpers": 2,
        "surviving_old_helper_references": 0,
        "old_representation_block": metadata(old_block.encode()),
        "new_representation_block": metadata(new_block.encode()),
        "old_local_open_bytes": len(OLD_OPEN.encode()), "new_local_open_bytes": len(NEW_OPEN.encode()),
        "old_table_body_bytes": sum(len(m[3].encode()) for m in matches(src["pruned"])),
        "new_table_body_bytes": sum(len(body.encode()) for body in bodies.values()),
        "full_file_saving_from_verified_pruned": len(raw["pruned"]) - len(data),
        "full_file_saving_from_original": len(raw["original"]) - len(data),
        "byte_cap": SOURCE_CAP_BYTES, "source_headroom": SOURCE_CAP_BYTES - len(data),
        "inverse_pruned": metadata(inverse_pruned.encode()),
        "inverse_base": metadata(inverse_base.encode()),
        "inverse_original": metadata(inverse_original.encode()),
        "every_remaining_original_non_table_byte_preserved": True,
        "original_attribution_preserved": True,
        "registered_conditional_theorem_unchanged": True,
        "RowsClosed_definition_unchanged": True, "row_counts_unchanged": True,
        "no_global_option_changes": True, "no_import_changes": True,
        "all_original_row_obligations_remain": True, "new_Lean_execution": False,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None,
        "row_partition_value_audit_sha256": sha(json.dumps(rows, sort_keys=True).encode()),
    }
    return data, manifest

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for role in EXPECTED:
        parser.add_argument("--" + role.replace("_", "-"), required=True)
    parser.add_argument("--output")
    parser.add_argument("--manifest")
    args = vars(parser.parse_args())
    raw = {}
    for role in EXPECTED:
        path = Path(args[role])
        need(path.is_file() and not path.is_symlink(), "regular input file: " + role)
        raw[role] = path.read_bytes()
    candidate, manifest = build(raw)
    if args["output"]:
        Path(args["output"]).write_bytes(candidate)
    if args["manifest"]:
        Path(args["manifest"]).write_bytes((json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps({key: manifest[key] for key in [
        "status", "output", "table_count", "literal_value_count",
        "full_file_saving_from_verified_pruned", "source_headroom",
        "every_remaining_original_non_table_byte_preserved",
        "concrete_row_closures_supplied", "full_H3_proof"]}, sort_keys=True))

if __name__ == "__main__":
    main()
