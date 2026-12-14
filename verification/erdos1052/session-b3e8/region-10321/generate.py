#!/usr/bin/env python3
"""Reversible single-file regional leaf builder; no complete H3 or Lean verdict."""
import argparse
import hashlib
import json
import re
from pathlib import Path

SPEC = json.loads(r'''{"schema":"e1052-region10321-source-inputs-v1","session_id":"sess-20261214-0606-b3e8","source_status":"SOURCE_ONLY_LEAN_PENDING","component_count":24,"components":[{"key":"prefix","module":"H3PrunedPackingB3e8","path":"prefix/H3PrunedPackingB3e8.lean","git_blob":"65aad54fb775472b5aa1b0f8918bfb7a9ed43c28","bytes":458717,"sha256":"cfeeafc2b372e699ceeab3a4d7b8b8e78418d97a7b9336b8442cdcb9fedd7c9d"},{"key":"row:lemmas/H3ResidualF2f3/Composition.lean","module":"lemmas.H3ResidualF2f3.Composition","path":"row/lemmas/H3ResidualF2f3/Composition.lean","bytes":10183,"sha256":"ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b","git_blob":"99f5e92b51879b5abea45d88790fe29eb2442891"},{"key":"row:lemmas/H3SegmentedF2f3/Adapter.lean","module":"lemmas.H3SegmentedF2f3.Adapter","path":"row/lemmas/H3SegmentedF2f3/Adapter.lean","bytes":3935,"sha256":"3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f","git_blob":"e39ffdc48eb1df5529125e4c224eaedcd7fee6df"},{"key":"row:lemmas/E1052Session9a73/Frontier.lean","module":"lemmas.E1052Session9a73.Frontier","path":"row/lemmas/E1052Session9a73/Frontier.lean","bytes":9768,"sha256":"da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4","git_blob":"abcd3b5449d3753f9397d489e11dfb6057868ea1"},{"key":"row:PackedPathB3e8.lean","module":"PackedPathB3e8","path":"row/PackedPathB3e8.lean","bytes":775,"sha256":"3f86f809433498703da171cb3ff2340b70303ce648528559d2ae8714c09cdf90","git_blob":"2693722e91f82e4dbf1d5756dffa1cde428e29f0"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Defs.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Defs","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Defs.lean","bytes":6008,"sha256":"d6cf61dcdf9fb720bcd4c353d7d39d30942ea5402a738bac807600264d2a5106","git_blob":"62423b50606b60e0e99a2f995bc931d4d4d2c62e"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block00.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block00","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block00.lean","bytes":749,"sha256":"8bc636f762a6a8f243c4ca49b79527910282384f09e6cc7fe596068a7b688d5c","git_blob":"31c93b4b33de44091cdc364394fab9b04325fa75"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block01.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block01","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block01.lean","bytes":749,"sha256":"c1525de55cb97436e9f38551ca39655a12c84c7c7b6741457e26856ae39aaccb","git_blob":"711a51378b962307bbda09e442e87f8c21f0e406"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block02.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block02","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block02.lean","bytes":750,"sha256":"71008e93ffae51511c311f4cbbe629b18bfe6b8cd010a8507faa70fb9ee1a2b1","git_blob":"cc15679f1716a829fc3c67a6e557a49867c85b68"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block03.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block03","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block03.lean","bytes":750,"sha256":"c3924b3db5c6129eaf5da903d89b2422c62a59d8ea98c76a7d84667259f7e862","git_blob":"b29fe23957ef9a4388d0ef86cec969aa258b747d"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block04.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block04","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block04.lean","bytes":750,"sha256":"f20caabd48f7798f2d7e1e042debb4170eca73f996fbfe00863f4122508eda0a","git_blob":"ad8fadc9a38f4ce422d1ea8303639ffa4af887c5"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block05.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block05","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block05.lean","bytes":750,"sha256":"1bb98a497ce90159e3658a194e31c27795227edcff53d1a1e5897399e7f619bd","git_blob":"4820ba5e9d2f4136c0f2abfad63fa14fef617a18"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block06.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block06","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block06.lean","bytes":750,"sha256":"d03729521476f2861607c56ed522eadab75a3e50617fd054bbd5fd1b257756c0","git_blob":"ea1f9ec171138d06c02ee09d6fb08d7ea323edca"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block07.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block07","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block07.lean","bytes":750,"sha256":"cfcd81c162b3572e1d8f9604997a43975e75be737344b1e058ba8d4c3ec761d6","git_blob":"5cafd619c0083c6d6a1c028521711bedbf270a42"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block08.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block08","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block08.lean","bytes":750,"sha256":"96054ca71c2be1b182f3abe3971c2fa0cd5fc8c699fef6fedc4e6395550c9eb0","git_blob":"bd2b24d1f76d05c9bea8df6199c1bc02c535c437"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block09.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block09","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block09.lean","bytes":750,"sha256":"273c28650906dacc16aa9ca3c69e94b368c5d53af06530a7fd9be81b7163fe1f","git_blob":"7c4ac71f2377e89fb0a93552dd2454c2a808d536"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block10.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block10","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block10.lean","bytes":750,"sha256":"d9509cef708c21f7e5d86507838465601aa1846c50403e1a54ea75e93fba673d","git_blob":"21c73d30c17081532a77f43cdcce889c15a46b92"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block11.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block11","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block11.lean","bytes":750,"sha256":"77af3d42123efe01a3fbf5d731c57bad12a7dd787b32b5c97e20b9139b1925de","git_blob":"a9de779c823a310d1646d0b70a640800ff35bfee"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block12.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block12","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block12.lean","bytes":750,"sha256":"94a179ce2f5326f309a530ffda802d39945331430fb693c81465f5ede0b54afe","git_blob":"a3da2afe30548d54f9eb0efbbf66c532a1b37a4b"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block13.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block13","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block13.lean","bytes":751,"sha256":"ca6b029fd9504dbfa7b181d42c458403e66323349d0f1e93c1e1234a7cf06817","git_blob":"dd186c454ccac198cfa8457f31023f6eda06a0b0"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Block14.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Block14","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Block14.lean","bytes":751,"sha256":"433ef4d11e690ba80dd3313aa9391cfc5fdd327a418bd9b911d93285b58ea803","git_blob":"8e6b0941a0901abaa26767c2c5bbb206e37dc000"},{"key":"row:lemmas/E1052SessionB3e8/Row841Compact/Final.lean","module":"lemmas.E1052SessionB3e8.Row841Compact.Final","path":"row/lemmas/E1052SessionB3e8/Row841Compact/Final.lean","bytes":5914,"sha256":"c42d7b468086baf10580e1aee73e6d168b16ada6c1701417fe2618768d8cdef4","git_blob":"998c8d418872dddb7c82fc2dd02fcd0126a90990"},{"key":"bridge","module":"RegionBridgeB3e8","path":"bridge/RegionBridgeB3e8.lean","bytes":7124,"sha256":"fd3c0627fd083ec5cb293491214e96aaa6c5c4a88e25a56f43c4f4d49562aaad","git_blob":"610f58cae0e82af432fadf4b4262845656d07f88"},{"key":"filter","module":"FilteredRowsB3e8","path":"filter/FilteredRowsB3e8.lean","bytes":2441,"sha256":"8422ee3368bceafb1f1cc6efbb2f12bde588dce150de056256e2160e100ed53a","git_blob":"fe1fd8a594d99c9f415fca189eb80fcd1e618b14"}],"canonical":{"path":"canonical/canonical-parent.lean","git_blob":"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a","bytes":8133,"sha256":"708988dcadb83915d26350370cdff2562b5d67608e1d9f5b2580059d718a7df4"},"canonical_type_sha256":"9a5993a8183b055eb451e5d70657c11693a9fb0f9b18df32f1e14a4a85e40960","regional_type_sha256":"47a29b6a7df7e3bf8a0796e70446351c84d62b0a12ed757f5be0e3281026e254","expected":{"source_bytes":517874,"source_sha256":"65c0ed19e1d64fe09a393df25b4a1f28eccf63bdef264575cc71da84e21f02e2","headroom":6414,"component_count":24,"row_body_bytes":46109,"contract_bytes":1661,"contract_sha256":"abc31c430d0dc21260bf8934f8410b2221a9847320f26960f54ac9707dbbe51c","canonical_type_bytes":1018,"region_type_bytes":1032,"inline_row_closure_premises":0,"full_H3_proof":false,"new_Lean_execution":false}}''')
INTRO = "/-!\n# Canonical regional candidate for Erdős 1052 at w = 10321\n\nSession sess-20261214-0606-b3e8. Every imported proof body and its original\ncredits are retained below. This internal candidate targets only w = 10321;\nthe complete original H3 assertion remains a separate obligation.\n-/\n"
TAIL_BEFORE_TYPE = "\nsection\nnamespace E1052SessionB3e8.Region10321\n\n/-- The original canonical assertion for the explicitly restricted value of w. -/\ntheorem registered :\n    "
TAIL_AFTER_TYPE = " :=\n  E1052SessionB3e8.RegionBridge.registered_in_of_local_rows\n    (fun w => w = 10321)\n    E1052SessionB3e8.FilteredRows.ordinary_at_10321\n    (E1052SessionB3e8.FilteredRows.holes_at_10321\n      E1052SessionB3e8.Row841Compact.closed)\n\nend E1052SessionB3e8.Region10321\nend\n\n#print axioms E1052SessionB3e8.Region10321.registered\n"
PUBLIC_ROOT = "E1052SessionB3e8.Region10321.registered"
MODULE = "H3Region10321B3e8"

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + bytes([0]) + data).hexdigest()

def meta(data):
    return {"bytes": len(data), "sha256": digest(data), "git_blob": git_blob(data)}

def check_bound(data, expected, label):
    for field, value in meta(data).items():
        need(value == expected[field], label + ": " + field)

def load_inputs(root):
    result = {}
    for row in [*SPEC["components"], SPEC["canonical"]]:
        path = root / row["path"]
        need(path.is_file() and not path.is_symlink(), "regular input: " + row["path"])
        data = path.read_bytes()
        data.decode("utf-8", errors="strict")
        check_bound(data, row, row["path"])
        result[row["path"]] = data
    return result

def canonical_types(data):
    text = data.decode("utf-8")
    marker = "def H3 : Prop := "
    need(text.count(marker) == 1, "unique original canonical H3")
    body = text.split(marker, 1)[1].split("\n\n/--", 1)[0]
    need(digest(body.encode("utf-8")) == SPEC["canonical_type_sha256"], "original type binding")
    binder = "∀ n w z s : ℕ, "
    need(body.startswith(binder) and body.count(binder) == 1, "canonical binder")
    regional = binder + "w = 10321 → " + body[len(binder):]
    need(digest(regional.encode("utf-8")) == SPEC["regional_type_sha256"], "regional type binding")
    need(regional.replace("w = 10321 → ", "", 1) == body, "only regional restriction added")
    return body, regional

def strip_imports(data):
    matches = list(re.finditer(rb"^import ([^\r\n]+)\n", data, re.M))
    need(matches, "at least one recorded import")
    header_end = matches[-1].end()
    header = data[:header_end]
    need(all(not line.strip() or line.startswith(b"import ") for line in header.splitlines()),
         "imports only in original module header")
    pieces, imports, cursor = [], [], 0
    for match in matches:
        pieces.append(data[cursor:match.start()])
        literal = match.group().decode("utf-8")
        modules = match.group(1).decode("utf-8").split()
        need(len(modules) == 1 and re.fullmatch(r"[A-Za-z0-9_.]+", modules[0]), "one simple import per line")
        imports.append({"original_byte_offset": match.start(), "text": literal, "module": modules[0]})
        cursor = match.end()
    pieces.append(data[cursor:])
    return b"".join(pieces), imports

def restored_components(candidate, manifest):
    need(meta(candidate) == manifest["candidate"], "candidate hash for inverse")
    prefix = manifest["fixed_prefix"].encode("utf-8")
    need(candidate.startswith(prefix), "fixed single-file header")
    cursor, restored = len(prefix), {}
    for part in manifest["parts"]:
        before = part["wrapper_prefix"].encode("utf-8")
        after = part["wrapper_suffix"].encode("utf-8")
        need(candidate[cursor:cursor + len(before)] == before, "recorded module wrapper")
        cursor += len(before)
        need(cursor == part["body_start_byte"], "exact body offset")
        body = candidate[cursor:cursor + part["body_bytes"]]
        need(len(body) == part["body_bytes"] and digest(body) == part["body_sha256"], "exact body bytes")
        cursor += len(body)
        need(candidate[cursor:cursor + len(after)] == after, "recorded module wrapper end")
        cursor += len(after)
        source = bytearray(body)
        for item in part["removed_imports"]:
            offset = item["original_byte_offset"]
            need(0 <= offset <= len(source), "inverse import offset")
            source[offset:offset] = item["text"].encode("utf-8")
        source = bytes(source)
        check_bound(source, part["source"], "inverse " + part["path"])
        restored[part["path"]] = source
    tail = manifest["fixed_tail"].encode("utf-8")
    need(candidate[cursor:] == tail, "exact final canonical leaf and no unrecorded bytes")
    return restored

def build(inputs):
    original_type, regional_type = canonical_types(inputs[SPEC["canonical"]["path"]])
    prefix = SPEC["components"][0]
    _, prefix_imports = strip_imports(inputs[prefix["path"]])
    common_imports = "".join(item["text"] for item in prefix_imports)
    need(len(prefix_imports) == 2, "one canonical and one Mathlib import")
    need(prefix_imports[0]["module"] ==
         "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1",
         "original canonical module")
    need(prefix_imports[1]["module"] == "Mathlib.Tactic.NormNum.Prime", "original Mathlib module")
    fixed_prefix = common_imports + "\n" + INTRO
    output = bytearray(fixed_prefix.encode("utf-8"))
    parts, seen = [], set()
    aliases = {"PureNumericDefault": "H3PrunedPackingB3e8",
               "H3ConditionalSuffixB3e8": "H3PrunedPackingB3e8"}
    for index, row in enumerate(SPEC["components"]):
        source = inputs[row["path"]]
        body, imports = strip_imports(source)
        if index:
            for imported in imports:
                dependency = aliases.get(imported["module"], imported["module"])
                need(dependency == "Init" or dependency in seen, "ordered imported dependency: " + dependency)
        before = "\n/- Module body: " + row["module"] + " -/\nsection\n"
        after = "\nend\n"
        output.extend(before.encode("utf-8"))
        start = len(output)
        output.extend(body)
        output.extend(after.encode("utf-8"))
        parts.append({
            "key": row["key"], "module": row["module"], "path": row["path"],
            "source": meta(source), "source_bytes": len(source), "body_bytes": len(body),
            "body_sha256": digest(body), "body_start_byte": start,
            "wrapper_prefix": before, "wrapper_suffix": after, "removed_imports": imports})
        seen.add(row["module"])
    fixed_tail = TAIL_BEFORE_TYPE + regional_type + TAIL_AFTER_TYPE
    output.extend(fixed_tail.encode("utf-8"))
    candidate = bytes(output)
    expected = SPEC["expected"]
    need(len(candidate) == expected["source_bytes"] and digest(candidate) == expected["source_sha256"],
         "complete frozen source bytes")
    need(len(candidate) <= 524288, "strict source byte budget")
    row_bytes = sum(part["body_bytes"] for part in parts if part["key"].startswith("row:"))
    need(row_bytes == 46109, "accepted repaired 21-module row fragment")
    need(len(parts) == 24, "one prefix, 21 row modules, bridge, filter")
    bridge = inputs[next(row["path"] for row in SPEC["components"] if row["key"] == "bridge")].decode("utf-8")
    marker = "theorem registered_in_of_local_rows"
    need(bridge.count(marker) == 1, "exact regional bridge")
    bridge_type = bridge.split(marker, 1)[1].split(" :\n    ", 1)[1].split(" :=\n", 1)[0]
    need(" ".join(bridge_type.replace("region w → ", "", 1).split()) ==
         " ".join(original_type.split()), "bridge retains full original canonical type")
    manifest = {
        "schema": "e1052-region10321-single-file-source-v1", "session_id": SPEC["session_id"],
        "status": "SOURCE_ONLY_LEAN_PENDING", "source_language": "Lean 4.33.1",
        "canonical": SPEC["canonical"], "canonical_type_sha256": SPEC["canonical_type_sha256"],
        "regional_type_sha256": SPEC["regional_type_sha256"], "candidate": meta(candidate),
        "public_root": PUBLIC_ROOT, "region": "w = 10321",
        "expanded_original_canonical_type": True, "row_closure_premises": 0,
        "full_H3_proof": False, "stock_verdict": None, "new_Lean_execution": False,
        "fixed_prefix": fixed_prefix, "fixed_tail": fixed_tail, "parts": parts,
        "module_scopes": "anonymous sections preserve per-module options and open scopes",
        "source_transform": "remove recorded imports only; preserve every remaining body byte",
        "component_count": len(parts), "row_component_count": 21, "row_body_bytes": row_bytes,
        "source_budget": {"limit_bytes": 524288, "candidate_bytes": len(candidate),
                          "headroom_bytes": 524288 - len(candidate)},
        "retained_global_tables": 24, "retained_original_literal_values": 922,
        "concrete_row": {"mode": "sixHoles", "w": 10321, "original_index": 32,
                         "search_exponent": 53, "cut": 57,
                         "segment_checks": 120, "ordered_paths": 121, "actions": 3837},
        "historical_source_verdicts": {
            "prefix": {"status": "PACKED_PRUNED_CONDITIONAL_PREFIX_VERIFIED",
                       "receipt_index": "685cd9c39a0fa11aacb544de84006ccdc1f8e4f6",
                       "actual_run": 49254246286},
            "row": {"status": "ALL_ORIGINAL_ROW_CONTRACTS_VERIFIED",
                    "receipt_index": "6de6bb962f19d1af8929f827f97b99b8414700e6",
                    "independent_actual_review": "99e88501f6538e8dcc60f00a4a07ed21b15999ac",
                    "accepted_finish_attempt": "finish-03",
                    "rejected_finish_attempts_preserved": ["finish-01", "finish-02"]},
            "bridge": {"receipt_index": "a6684f1815439fd187908a03b01509f1f6da1e20",
                       "actual_run": 49252946790},
            "filter": {"receipt_index": "435846240ef6ebc2f4c09834d401163a682d98a8"}},
        "first_internal_compile_and_kernel_timeout_seconds": 1200,
        "official_stock_timeout_seconds": 1800,
        "no_inherited_leaf_verdict": True}
    restored = restored_components(candidate, manifest)
    need(all(restored[row["path"]] == inputs[row["path"]] for row in SPEC["components"]),
         "all 24 byte-exact source inverses")
    manifest["all_24_component_inverses_verified"] = True
    return candidate, manifest

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    inputs = load_inputs(args.inputs)
    candidate, manifest = build(inputs)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / (MODULE + ".lean")).write_bytes(candidate)
    report = json.dumps(manifest, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    (args.out / "source-transform.json").write_bytes(report.encode("utf-8"))
    print(json.dumps({"candidate": manifest["candidate"], "source_budget": manifest["source_budget"],
                      "all_24_component_inverses_verified": True,
                      "row_closure_premises": 0, "full_H3_proof": False,
                      "status": manifest["status"]}, sort_keys=True))

if __name__ == "__main__":
    main()
