#!/usr/bin/env python3
"""Independent source-only review of the frozen w=10321 single-file leaf.

No Lean, native checker, network, shared-branch mutation, or source edit occurs.
Only pure Python generation and owned review outputs are written.
"""
import ast
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "h3-work/runtime_review/region10321"
OUT = Path(__file__).resolve().parent
EXPECTED = {
    "generate.py": "328da62bb0c908ddc05100a50e169dd587bdf1bf",
    "build_contract.py": "df704792d286ff231ab07cae1cbfb992cd8c11de",
    "generated/H3Region10321B3e8.lean": "e91c7c2eb0d66e4d1ba6ec82d30625c569d148f9",
    "generated/Region10321ContractB3e8.lean": "e781d453c62f2c1045dae6743ca462c901329ce1",
    "generated/source-transform.json": "c93f6f372c458c3755dc7b3c70a3818374ac763e",
}
CHECKS = []
def need(ok, label):
    if not ok:
        raise AssertionError(label)
    CHECKS.append(label)
def meta(b):
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}
def read(p):
    need(p.is_file() and not p.is_symlink(), "regular file " + str(p.relative_to(ROOT)))
    b = p.read_bytes()
    b.decode("utf-8", "strict")
    return b
def strip_comments(s):
    # Preserve every newline and character offset. Handle nested Lean comments.
    a = list(s); i = 0; depth = 0; string = False
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                a[i:i+2] = "  "; depth += 1; i += 2
            elif s.startswith("-/", i):
                a[i:i+2] = "  "; depth -= 1; i += 2
            else:
                if s[i] != "\n": a[i] = " "
                i += 1
        elif string:
            if s[i] == "\\":
                for j in range(i, min(i+2, len(s))):
                    if s[j] != "\n": a[j] = " "
                i += 2
            elif s[i] == '"':
                a[i] = " "; string = False; i += 1
            else:
                if s[i] != "\n": a[i] = " "
                i += 1
        elif s.startswith("/-", i):
            a[i:i+2] = "  "; depth = 1; i += 2
        elif s.startswith("--", i):
            while i < len(s) and s[i] != "\n":
                a[i] = " "; i += 1
        elif s[i] == '"':
            a[i] = " "; string = True; i += 1
        else:
            i += 1
    need(depth == 0 and not string, "comments and strings close")
    return "".join(a)
def inventory(body, label):
    text = strip_comments(body.decode("utf-8"))
    stack = []; declarations = []; diagnostics = []; options = []
    local_instances = 0; private_names = []
    for i, line in enumerate(text.splitlines(), 1):
        s = line.strip()
        m = re.fullmatch(r"(section|namespace)(?:\s+([A-Za-z0-9_.]+))?", s)
        if m:
            stack.append((m.group(1), m.group(2), i))
            continue
        m = re.fullmatch(r"end(?:\s+([A-Za-z0-9_.]+))?", s)
        if m:
            need(bool(stack), label + ": no scope underflow")
            kind, name, start = stack.pop()
            need(m.group(1) is None or m.group(1) == name,
                 label + ": exact named scope close")
            continue
        if s.startswith("set_option "):
            options.append({"line": i, "text": s, "scoped_in": s.endswith(" in")})
        if s.startswith("#print axioms "):
            ns = ".".join(x[1] for x in stack if x[0] == "namespace" and x[1])
            n = s.removeprefix("#print axioms ")
            diagnostics.append(n if "." in n else ns + "." + n)
        if s.startswith("local instance "): local_instances += 1
        if re.match(r"^(?:variable|universe)\b", s):
            raise AssertionError(label + ": unexpected section variable")
        if re.match(r"^(?:axiom|unsafe|opaque|run_elab|elab|syntax|macro)\b", s):
            raise AssertionError(label + ": unexpected custom elaborator or axiom")
        m = re.match(r"^(private )?(?:noncomputable )?(def|theorem|abbrev|inductive|structure)\s+([^\s:(]+)", s)
        if m:
            ns = ".".join(x[1] for x in stack if x[0] == "namespace" and x[1])
            n = ns + "." + m.group(3) if ns else m.group(3)
            declarations.append(n)
            if m.group(1): private_names.append(n)
    need(not stack, label + ": balanced source scopes")
    need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", text),
         label + ": no proof placeholder or native_decide")
    need("_private." not in text, label + ": no hard-coded private kernel name")
    return {"options": options, "diagnostics": diagnostics,
            "local_instances": local_instances, "private_names": private_names,
            "source_declaration_names": declarations}

def main():
    files = {}
    for p, expected in EXPECTED.items():
        b = read(SOURCE / p)
        need(meta(b)["git_blob"] == expected, "frozen packet " + p)
        files[p] = meta(b)
    for p in ["generate.py", "build_contract.py"]:
        ast.parse((SOURCE / p).read_bytes())
        need(True, "Python AST " + p)
    candidate = (SOURCE / "generated/H3Region10321B3e8.lean").read_bytes()
    guard = (SOURCE / "generated/Region10321ContractB3e8.lean").read_bytes()
    manifest = json.loads((SOURCE / "generated/source-transform.json").read_bytes())
    need(len(candidate) == 517874 and 524288 - len(candidate) == 6414, "complete source byte budget")
    need(manifest["candidate"] == meta(candidate), "manifest candidate binding")
    need(manifest["status"] == "SOURCE_ONLY_LEAN_PENDING" and
         manifest["new_Lean_execution"] is False and manifest["stock_verdict"] is None and
         manifest["full_H3_proof"] is False, "honest source-only status")
    need(len(manifest["parts"]) == 24 and manifest["row_component_count"] == 21,
         "all original component counts")
    canonical = read(SOURCE / "inputs/canonical/canonical-parent.lean")
    need(meta(canonical)["git_blob"] == "462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a",
         "immutable original canonical parent")
    marker = b"def H3 : Prop := "
    need(canonical.count(marker) == 1, "unique original H3")
    original = canonical.split(marker,1)[1].split(b"\n\n/--",1)[0]
    binder = "∀ n w z s : ℕ, ".encode()
    need(original.startswith(binder), "original four natural binders")
    regional = binder + "w = 10321 → ".encode() + original[len(binder):]
    need(len(original) == 1018 and len(regional) == 1032, "exact canonical and regional type lengths")
    need(meta(original)["sha256"] == manifest["canonical_type_sha256"], "exact canonical type digest")
    need(meta(regional)["sha256"] == manifest["regional_type_sha256"], "exact regional type digest")
    leaf_start = b"theorem registered :\n    "
    leaf = candidate.rsplit(leaf_start,1)[1]
    need(leaf.split(b" :=\n",1)[0] == regional, "leaf has only the explicit region restriction")
    need(guard.split(b"theorem exact_registered_contract :\n    ",1)[1].split(b" :=\n",1)[0] == regional,
         "independent guard repeats full original regional type")
    need(b"@E1052SessionB3e8.Region10321.registered" in guard, "guard explicitly binds final leaf")
    proof = b"""  E1052SessionB3e8.RegionBridge.registered_in_of_local_rows
    (fun w => w = 10321)
    E1052SessionB3e8.FilteredRows.ordinary_at_10321
    (E1052SessionB3e8.FilteredRows.holes_at_10321
      E1052SessionB3e8.Row841Compact.closed)"""
    need(leaf.split(b" :=\n",1)[1].split(b"\n\nend ",1)[0] == proof,
         "direct proof consumes actual row closure with no extra premise")
    need(not any(x in regional for x in [b"RowsClosed", b"ordinaryAt", b"holesAt", b"closed :"]),
         "no residual finite-row oracle in public type")

    parts = []
    cursor = len(manifest["fixed_prefix"].encode())
    need(candidate[:cursor] == manifest["fixed_prefix"].encode(), "exact common header")
    aliases = {"PureNumericDefault":"H3PrunedPackingB3e8",
               "H3ConditionalSuffixB3e8":"H3PrunedPackingB3e8"}
    seen = set()
    all_declarations = []
    for index, part in enumerate(manifest["parts"]):
        source = read(SOURCE / "inputs" / part["path"])
        need(meta(source) == part["source"], "component hash " + part["module"])
        # Independent line-based import removal with exact byte offsets.
        offset = 0; imports = []; kept = []
        body_started = False
        for line in source.splitlines(keepends=True):
            m = re.fullmatch(rb"import ([A-Za-z0-9_.]+)\n", line)
            if m:
                need(not body_started, "all imports precede body " + part["module"])
                imports.append({"module": m.group(1).decode(), "original_byte_offset": offset,
                                "text": line.decode()})
            else:
                kept.append(line)
                if line.strip(): body_started = True
            offset += len(line)
        body = b"".join(kept)
        need(imports == part["removed_imports"], "exact import inventory " + part["module"])
        before = ("\n/- Module body: " + part["module"] + " -/\nsection\n").encode()
        after = b"\nend\n"
        need(before.decode() == part["wrapper_prefix"] and after.decode() == part["wrapper_suffix"],
             "anonymous section only " + part["module"])
        need(candidate[cursor:cursor+len(before)] == before, "exact wrapper opening " + part["module"])
        cursor += len(before)
        need(cursor == part["body_start_byte"], "exact body offset " + part["module"])
        need(candidate[cursor:cursor+len(body)] == body, "every non-import body byte " + part["module"])
        need(len(body) == part["body_bytes"] and meta(body)["sha256"] == part["body_sha256"],
             "body digest " + part["module"])
        cursor += len(body)
        need(candidate[cursor:cursor+len(after)] == after, "exact wrapper close " + part["module"])
        cursor += len(after)
        inverse = bytearray(body)
        for imported in imports:
            at = imported["original_byte_offset"]
            inverse[at:at] = imported["text"].encode()
            if index:
                dependency = aliases.get(imported["module"], imported["module"])
                need(dependency == "Init" or dependency in seen,
                     "already present imported dependency " + part["module"] + ":" + dependency)
        need(bytes(inverse) == source, "independent byte-exact inverse " + part["module"])
        if part["key"].startswith("row:"):
            relative = part["path"].removeprefix("row/")
            accepted = read(ROOT / "h3-work/frontier-block-b3e8/project" / relative)
            need(source == accepted, "accepted actual Row841 source " + relative)
        inv = inventory(body, part["module"])
        all_declarations.extend(inv["source_declaration_names"])
        parts.append({"module": part["module"], "source": meta(source), "body": meta(body),
                      "imports": imports, "scope_inventory": inv})
        seen.add(part["module"])
    need(candidate[cursor:] == manifest["fixed_tail"].encode(), "no unaccounted final bytes")
    candidate_inventory = inventory(candidate, "single-file candidate")
    guard_inventory = inventory(guard, "independent guard")
    need(len(all_declarations) == len(set(all_declarations)),
         "no duplicate written declaration names across module bodies")
    need(sum(p["body"]["bytes"] for p in parts if p["module"].startswith("lemmas.")
             or p["module"] == "PackedPathB3e8") == 46109, "repaired compact row fragment budget")
    need(sum(p["body"]["bytes"] for p in parts) == 514203, "complete body byte sum")
    need(len(candidate_inventory["diagnostics"]) == 39 and len(guard_inventory["diagnostics"]) == 1,
         "39 source audit commands and one guard audit command")
    need(len(candidate_inventory["options"]) == 63 and
         sum(not x["scoped_in"] for x in candidate_inventory["options"]) == 53,
         "all inherited 53 module-level and ten scoped options preserved")
    need(parts[21]["source"]["git_blob"] == "998c8d418872dddb7c82fc2dd02fcd0126a90990",
         "accepted finish-03 Final pin")
    need(manifest["historical_source_verdicts"]["row"]["receipt_index"] ==
         "6de6bb962f19d1af8929f827f97b99b8414700e6", "full actual Row841 receipt provenance")
    need(manifest["retained_global_tables"] == 24 and manifest["retained_original_literal_values"] == 922,
         "no global table omission claimed")
    genout = OUT / "reproduction"
    commands = [
        [sys.executable, str(SOURCE/"generate.py"), "--inputs", str(SOURCE/"inputs"), "--out", str(genout)],
        [sys.executable, str(SOURCE/"build_contract.py"), "--original",
         str(SOURCE/"inputs/canonical/canonical-parent.lean"), "--out", str(genout/"Region10321ContractB3e8.lean")]
    ]
    receipts = []
    for i, command in enumerate(commands):
        p = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
        (OUT/f"source-cli-{i}.stdout").write_bytes(p.stdout)
        (OUT/f"source-cli-{i}.stderr").write_bytes(p.stderr)
        need(p.returncode == 0, "actual pure Python CLI exit zero " + str(i))
        receipts.append({"argv": command, "exit_code": p.returncode,
                         "stdout": meta(p.stdout), "stderr": meta(p.stderr)})
    for name in ["H3Region10321B3e8.lean", "Region10321ContractB3e8.lean", "source-transform.json"]:
        need((genout/name).read_bytes() == (SOURCE/"generated"/name).read_bytes(),
             "independently reproduced complete output " + name)
    report = {
        "schema":"e1052-region10321-independent-source-review-v1",
        "session_id":"sess-20261214-0606-b3e8",
        "status":"INTERNAL_SOURCE_REVIEW_PASSED_LEAN_PENDING",
        "new_Lean_execution":False,"ref_mutation":False,"stock_verdict":None,
        "full_H3_proof":False,"candidate":meta(candidate),"guard":meta(guard),"packet":files,
        "canonical_parent":meta(canonical),"original_type":meta(original),"regional_type":meta(regional),
        "additional_premise":"w = 10321","residual_row_closure_premises":0,
        "direct_proof":proof.decode(),"component_count":24,"all_body_inverses_exact":True,
        "source_budget":{"limit":524288,"bytes":len(candidate),"headroom":524288-len(candidate),
                         "row_fragment":46109,"all_body_bytes":sum(p["body"]["bytes"] for p in parts)},
        "scope_assessment":{
            "wrappers":"One anonymous section surrounds each unchanged body; all original namespace/section commands balance.",
            "imported_options":"Section boundaries prevent module-level option/open/local-instance leakage.",
            "private_names":"No hard-coded _private kernel names or duplicate written declaration names were found. Actual flattened elaboration remains the gate.",
            "retained_options":candidate_inventory["options"],
            "stock_limitation":"The internal baseline retains 53 unscoped option commands and 39 audit commands. These have not been normalized or accepted by the upstream stock checker.",
            "post_proof_pruning":"No table omission or dependency pruning is included."},
        "expected_audit_names":candidate_inventory["diagnostics"]+guard_inventory["diagnostics"],
        "components":parts,"pure_python_commands":receipts,"checks_passed":len(CHECKS),
        "meaning":"Exact source integration and statement review only. The forthcoming strict compile and independent kernel replay must establish the whole single-file regional theorem."
    }
    (OUT/"source-review.json").write_bytes((json.dumps(report,sort_keys=True,ensure_ascii=False,indent=2)+"\n").encode())
    print(json.dumps({"status":report["status"],"checks_passed":len(CHECKS),"candidate":meta(candidate),
                      "guard":meta(guard),"audit_commands":40,"source_headroom":6414,
                      "new_Lean_execution":False},sort_keys=True))
if __name__ == "__main__":
    main()
