#!/usr/bin/env python3
"""Reversible source factoring of the conditional H3 prefix; no Lean verdict."""

import argparse
import hashlib
import json
import re
from pathlib import Path

SESSION = "sess-20261214-0606-b3e8"
PREFIX_COMMIT = "9065dd28374e9b0cb7c9455c510a7a0b0852a76c"
NUMERIC_COMMIT = "d4fce856ac3b981e2bccf41f52c8d9082863ca50"
NAMESPACE = "E1052H3B3e8.NumericSuffix"
NAMES = ["ordinary" + str(i) for i in range(22)] + ["sixHoles0", "sixHoles1"]
COUNTS = [40] * 21 + [9, 40, 33]
PATTERN = re.compile(
    r"(?m)^(def\s+(ordinary\d+|sixHoles\d+)\s*:\s*List Nat\s*:=\s*\[)([^\]]*)(\])")
MARKER = ("section\nnamespace WitegNumericInstructions\n"
          "open WitegForest WitegRejectedCover\ndef ordinary0")
LOCAL_OPEN = "open E1052H3B3e8.NumericSuffix\n"
NOTE = ("/- Exact certificate-value factoring: sess-20261214-0606-b3e8.\n"
        "    Checked identities: math-work Actions run 49234072528. -/\n")
EXPECTED = {
    "prefix": {"bytes": 497795,
               "sha256": "7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613",
               "git_blob": "8f690ba8a34af414d2b38a0914639c00fdacd6bc"},
    "core": {"bytes": 350975,
             "sha256": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
             "git_blob": "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965"},
    "helpers": {"bytes": 2240,
                "sha256": "5be83e8470e391b0561a35a36c2af2ab2850980707e1e68a9e494f853051a9ac",
                "git_blob": "f1a291e1633d590e66435b3cea56e353d8ad1ea7"},
    "tables": {"bytes": 157930,
               "sha256": "db9de75a2bfd9b31b96675c68a82bb625c85e534985aded5fc508f9e46231570",
               "git_blob": "1b2559f003f16003018e65c6eeed20b79cf577e3"},
}
OUTPUT_SHA256 = "3a40781b5f0cdc4f60033205eac76d8c7d4a74563ce6867173dc40263bc7b8fe"


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def metadata(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}


def read_bound(path, role):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "regular input file required: " + role)
    data = path.read_bytes()
    need(metadata(data) == EXPECTED[role], "immutable source binding: " + role)
    text = data.decode("utf-8")
    need(text.encode("utf-8") == data, "UTF-8 roundtrip: " + role)
    return text


def table_matches(text):
    matches = list(PATTERN.finditer(text))
    need([m[2] for m in matches] == NAMES, "exact 24 table names and source order")
    for match, count in zip(matches, COUNTS):
        need(len(cells(match[3])) == count, "exact table count: " + match[2])
    return matches


def cells(body):
    return [s.strip() for s in body.split(",") if s.strip()]


def original_values(text):
    result = []
    for match in table_matches(text):
        strings = cells(match[3])
        need(all(re.fullmatch(r"0x[0-9a-f]+", value) for value in strings),
             "original hexadecimal Nat literals")
        values = [int(value, 16) for value in strings]
        need(match[3] == ",\n".join(hex(n) for n in values),
             "original canonical literal layout required for arithmetic inverse")
        result.extend(values)
    need(len(result) == 922, "922 original certificate values")
    return result


def decoder_constants(helpers):
    pattern = (r"(?m)^def c(\d+)\(n:Nat\):Nat:=n/128\*"
               r"(0x[0-9a-f]+)\+(0x[0-9a-f]+)\+n%128$")
    found = list(re.finditer(pattern, helpers))
    need([int(m[1]) for m in found] == list(range(25)), "exact 25 numerical helpers")
    need(len(re.findall(r"(?m)^def\b", helpers)) == 25, "unexpected helper definition")
    constants = [(int(m[2], 16), int(m[3], 16)) for m in found]
    for multiplier, suffix in constants:
        need(multiplier >= 128 and multiplier & (multiplier - 1) == 0,
             "power-of-two helper multiplier")
        need(suffix % 128 == 0 and 0 <= suffix < multiplier, "bounded suffix constant")
    return constants


def decode(expression, constants):
    if re.fullmatch(r"0x[0-9a-f]+", expression):
        return int(expression, 16)
    match = re.fullmatch(r"c(\d+) (0x[0-9a-f]+)", expression)
    need(match is not None and int(match[1]) < len(constants), "exact numerical expression")
    multiplier, suffix = constants[int(match[1])]
    argument = int(match[2], 16)
    return (argument // 128) * multiplier + suffix + argument % 128


def helper_insertion(helper_module):
    need(helper_module.startswith("import Init\n\n"), "single harness import")
    body = helper_module.removeprefix("import Init\n\n")
    need(body.startswith("namespace " + NAMESPACE + "\n") and
         body.endswith("end " + NAMESPACE + "\n"), "helper namespace boundaries")
    need(not re.search(r"(?m)^import\b", body), "helper import leakage")
    return NOTE + body + "\n"


def forward(prefix, helpers, tables):
    table_matches(prefix)
    encoded = {m[2]: m[3] for m in table_matches(tables)}
    need(prefix.count(MARKER) == 1, "unique original table section")
    need(NAMESPACE not in prefix and LOCAL_OPEN not in prefix, "new helper namespace must be fresh")
    offset = prefix.index(MARKER)
    need(prefix[:offset].endswith("end WitegNumericInstructions\nend\n\n"),
         "insert helpers outside the original namespace and section")
    result = PATTERN.sub(lambda m: m[1] + encoded[m[2]] + m[4], prefix)
    block = helper_insertion(helpers)
    result = result.replace(MARKER, block +
        "section\nnamespace WitegNumericInstructions\nopen WitegForest WitegRejectedCover\n" +
        LOCAL_OPEN + "def ordinary0", 1)
    need(result.count(block) == 1 and result.count(LOCAL_OPEN) == 1, "single scoped helper insertion")
    return result


def inverse(candidate, helpers):
    """Reconstruct original literal bodies arithmetically, without saved original bodies."""
    block = helper_insertion(helpers)
    need(candidate.count(block) == 1 and candidate.count(LOCAL_OPEN) == 1,
         "exact inserted regions required by inverse")
    constants = decoder_constants(helpers)
    restored = candidate.replace(block, "", 1).replace(LOCAL_OPEN, "", 1)
    table_matches(restored)
    return PATTERN.sub(lambda m: m[1] +
        ",\n".join(hex(decode(cell, constants)) for cell in cells(m[3])) + m[4], restored)


def outside_table_bodies(text):
    return PATTERN.sub(lambda m: m[1] + "<TABLE_BODY:" + m[2] + ">" + m[4], text)


def write_new_or_identical(path, data):
    path = Path(path)
    need(not path.is_symlink(), "output must not be a symbolic link")
    need(not path.exists() or path.read_bytes() == data,
         "refusing to overwrite a different output: " + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["prefix", "core", "helpers", "tables", "output", "manifest"]:
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    prefix, core, helpers, tables = [read_bound(getattr(args, role), role)
                                    for role in ["prefix", "core", "helpers", "tables"]]
    original = original_values(prefix)
    need(original_values(core) == original, "original prefix/core value identity")
    prefix_tables, core_tables = table_matches(prefix), table_matches(core)
    need(all(a[3] == b[3] for a, b in zip(prefix_tables, core_tables)),
         "prefix and verified numeric core list bodies differ")
    constants = decoder_constants(helpers)
    encoded_tables = table_matches(tables)
    encoded_values = [decode(cell, constants)
                      for match in encoded_tables for cell in cells(match[3])]
    need(encoded_values == original, "all 922 unchanged Nat values")
    output = forward(prefix, helpers, tables)
    restored = inverse(output, helpers)
    need(restored.encode("utf-8") == prefix.encode("utf-8"), "byte-exact arithmetic inverse")
    need(forward(restored, helpers, tables) == output, "forward-after-inverse roundtrip")
    block = helper_insertion(helpers)
    stripped = output.replace(block, "", 1).replace(LOCAL_OPEN, "", 1)
    need(outside_table_bodies(stripped) == outside_table_bodies(prefix),
         "every original byte outside the 24 table bodies must be preserved")
    table_start = prefix.index(MARKER)
    table_end = prefix.index("\nend WitegNumericInstructions\nend\n", table_start)
    section_skeleton = outside_table_bodies(prefix[table_start:table_end])
    need(not re.search(r"\bc\d+\b", section_skeleton), "local open shadows an old table-section identifier")
    signature_pattern = r"(?m)^theorem registered_of_rows\b[\s\S]*?:="
    old_signature = re.findall(signature_pattern, prefix)
    new_signature = re.findall(signature_pattern, output)
    need(len(old_signature) == 1 and new_signature == old_signature,
         "exact registered_of_rows signature")
    row_lists = []
    for name, count in [("ordinaryRows", 849), ("sixHoleRows", 73)]:
        pattern = r"(?m)^def " + name + r"\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]"
        before, after = list(re.finditer(pattern, prefix)), list(re.finditer(pattern, output))
        need(len(before) == len(after) == 1 and before[0][0] == after[0][0],
             "original row-list definition: " + name)
        need(len(cells(before[0][1])) == count, "original row-list length: " + name)
        row_lists.append({"name": name, "length": count,
                          "declaration_sha256": sha(before[0][0].encode())})
    header = prefix[:prefix.index("section\n")]
    need(output.startswith(header), "original imports and attribution")
    need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom)\b", output),
         "unexpected proof escape in conditional source")
    data = output.encode("utf-8")
    need(sha(data) == OUTPUT_SHA256 and len(data) == 485623, "deterministic output identity")
    table_records = []
    first = 0
    for old, new, count in zip(prefix_tables, encoded_tables, COUNTS):
        table_records.append({
            "name": old[2], "first_scalar_index": first, "length": count,
            "original_body": {"bytes": len(old[3].encode()), "sha256": sha(old[3].encode())},
            "encoded_body": {"bytes": len(new[3].encode()), "sha256": sha(new[3].encode())},
            "verified_identity_theorem": NAMESPACE + ".TableContracts." + old[2] + "_exact",
        })
        first += count
    manifest = {
        "schema": "e1052-conditional-suffix-prefix-v1",
        "session_id": SESSION,
        "status": "CONDITIONAL_SOURCE_PREPARED_COMPILATION_PENDING",
        "proposed_package_path": "verification/erdos1052/session-b3e8/conditional-suffix",
        "inputs": EXPECTED,
        "original_prefix": {"repository": "tharunekam/math-work", "commit": PREFIX_COMMIT,
                            "path": "lemmas/H3Prefix0366.lean"},
        "verified_numeric_inputs": {
            "repository": "tharunekam/math-work", "commit": NUMERIC_COMMIT,
            "path_prefix": "verification/erdos1052/session-b3e8/numeric-suffix/sources",
            "run_id": 49234072528, "job_id": 151464612482,
            "complete_result_git_blob": "824c4f26c497ddbd0aab7fbf246408ab657db2af",
        },
        "output": {"file": "H3ConditionalSuffixB3e8.lean", **metadata(data)},
        "source_accounting": {
            "original_bytes": len(prefix.encode()), "output_bytes": len(data),
            "net_saved_bytes": len(prefix.encode()) - len(data),
            "original_table_body_bytes": sum(len(m[3].encode()) for m in prefix_tables),
            "encoded_table_body_bytes": sum(len(m[3].encode()) for m in encoded_tables),
            "helper_insertion_bytes": len(block.encode()), "local_open_bytes": len(LOCAL_OPEN.encode()),
            "bytes_below_512_KiB": 524288 - len(data),
        },
        "reversibility": {
            "inverse_reconstructs_literals_arithmetically": True,
            "inverse_uses_saved_original_bodies": False,
            "inverse_byte_identical_to_original": True,
            "inverse": metadata(restored.encode()),
            "forward_after_inverse_byte_identical": True,
            "outside_table_bodies_sha256": sha(outside_table_bodies(prefix).encode()),
            "every_original_byte_outside_24_table_bodies_preserved": True,
        },
        "scope": {
            "helper_namespace": NAMESPACE, "new_pure_Nat_helper_definitions": 25,
            "helper_block_sha256": sha(block.encode()), "local_open": LOCAL_OPEN.rstrip(),
            "open_limited_to_existing_table_section": True,
            "public_Witeg_names_preserved": True, "original_imports_preserved": True,
            "registered_theorem": "WitegRejectedCover.registered_of_rows",
            "registered_signature": old_signature[0],
            "registered_signature_sha256": sha(old_signature[0].encode()),
            "original_RowsClosed_premise_remains_explicit": True,
            "identity_audit_proofs_inlined": False, "source_pruning_performed": False,
        },
        "attribution": {"original_header_bytes": len(header.encode()),
                        "original_header_sha256": sha(header.encode()),
                        "original_header_byte_identical": True},
        "row_lists": row_lists, "table_replacements": table_records,
        "source_hole_scan_clear": True,
        "conditional_prefix_compiled": False, "conditional_prefix_kernel_replayed": False,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None,
    }
    write_new_or_identical(args.output, data)
    write_new_or_identical(args.manifest, (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps({
        "status": manifest["status"], "output": manifest["output"],
        "source_accounting": manifest["source_accounting"],
        "arithmetic_inverse_sha256": manifest["reversibility"]["inverse"]["sha256"],
        "all_original_bytes_outside_table_bodies_preserved": True,
        "exact_registered_signature_preserved": True,
        "conditional_prefix_compiled": False, "full_H3_proof": False, "stock_verdict": None,
    }, indent=2))


if __name__ == "__main__":
    main()
