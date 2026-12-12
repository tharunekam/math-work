#!/usr/bin/env python3
"""Read-only source/metadata review. Does not emit Lean proof copies or run Lean."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent
SESSION = "sess-20261211-2255-82f0"
LEAN_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PACKET_PIN = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"


def binding(path):
    raw = path.read_bytes()
    return {
        "path": str(path.relative_to(WORKSPACE)),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def main():
    prior = WORKSPACE / "e107-fullpacket-preflight-82f0"
    manifest_path = prior / "source-manifest.json"
    manifest = json.loads(manifest_path.read_bytes())
    audit_path = prior / "source-audit.json"
    audit = json.loads(audit_path.read_bytes())
    rows = manifest["files"]
    leaves = sorted((r for r in rows if r["kind"] == "proof"), key=lambda r: r["id"])
    reducers = [r for r in rows if r["kind"] == "reduction"]
    assert len(rows) == 52 and len(leaves) == 36 and len(reducers) == 16
    assert all(r["theorem"] == "OMA.solution" for r in leaves)
    root = next(r for r in rows if r["id"] == "root")
    assert audit["provided_obligations"] == 51
    assert audit["exact_once_coverage"] is True

    primary_specs = [
        ("Term.lean", "src/Lean/Elab/Term.lean", "bde7a71b234a7d0e787614834662468bd68f3d06", [[18, 22]]),
        ("DeclModifiers.lean", "src/Lean/Elab/DeclModifiers.lean", "21c664badcd7d886d2be79349e3f3c21476d3a81", [[239, 251], [263, 286], [326, 343]]),
        ("ResolveName.lean", "src/Lean/ResolveName.lean", "b687cc6b3cb76fc6a2f6f726d494f46ea541614b", [[118, 162], [194, 216]]),
        ("Command.lean", "src/Lean/Parser/Command.lean", "593b92e505e09d437e0070bfd2af864709787de8", [[301, 318]]),
    ]
    primary = []
    for name, remote, blob, spans in primary_specs:
        item = binding(HERE / "primary" / name)
        assert item["git_blob"] == blob
        item.update({"repository": "leanprover/lean4", "commit": LEAN_PIN, "source_path": remote,
                     "url": f"https://github.com/leanprover/lean4/blob/{LEAN_PIN}/{remote}",
                     "relevant_line_spans": spans})
        primary.append(item)
    dm = (HERE / "primary/DeclModifiers.lean").read_bytes().decode()
    rn = (HERE / "primary/ResolveName.lean").read_bytes().decode()
    assert "else currNamespace ++ shortName" in dm
    assert "let resolvedId    := ns ++ id" in rn
    assert "| []          => resolveUsingNamespace env opts id p" in rn
    assert "match resolveExact env opts id with" in rn

    representative_paths = [
        ("leaf05", prior / "representatives/leaf05.lean"),
        ("leaf12", WORKSPACE / "e107-case373-preflight-82f0/originals/leaf12.lean"),
    ]
    representatives = []
    for rid, path in representative_paths:
        source = path.read_bytes().decode()
        expected = next(r for r in rows if r["id"] == rid)
        item = binding(path)
        assert item["sha256"] == expected["sha256"] and item["git_blob"] == expected["git_blob"]
        declarations = re.findall(r"^(?:theorem|def|abbrev)\s+([^\s:]+)", source, re.M)
        scope_commands = re.findall(r"^(?:namespace|end|open|export|attribute|notation|instance)\b.*", source, re.M)
        assert declarations == ["OMA.solution"] and not scope_commands and "_root_" not in source
        imports = re.findall(r"^import (\S+)$", source, re.M)
        assert imports == expected["imports"]
        item.update({"id": rid, "immutable_source_commit": PACKET_PIN, "immutable_source_path": expected["source_path"],
                     "range_half_open": expected["range"], "imports": imports, "public_declarations": declarations,
                     "private_definition_count": len(re.findall(r"^private def ", source, re.M)),
                     "scope_commands": scope_commands, "root_qualified_tokens": 0,
                     "solution_mentions": source.count("OMA.solution"), "ordinary_credit_block_retained": True})
        representatives.append(item)

    planned_exports = [{"id": r["id"], "original_source_path": r["source_path"],
                        "original_sha256": r["sha256"], "original_git_blob": r["git_blob"],
                        "original_bytes": r["bytes"], "range_half_open": r["range"],
                        "unchanged_imports": r["imports"], "unchanged_type": r["target"],
                        "proposed_namespace": "E107ClosureLeaf" + r["id"][4:],
                        "predicted_export": "E107ClosureLeaf" + r["id"][4:] + ".OMA.solution"}
                       for r in leaves]
    assert len({r["predicted_export"] for r in planned_exports}) == 36
    shortest = sorted(leaves, key=lambda r: r["bytes"])[:2]
    report = {
        "schema": "e107-unverified-namespace-closure-design-v1", "session_id": SESSION,
        "status": "UNVERIFIED_FUTURE_DESIGN", "scope": "Read-only design for separate validation-only full-990 assembly copies",
        "no_proof_copies_generated": True, "no_lean_execution": True, "no_ci_execution": True,
        "no_git_mutation": True, "no_full_990_claim": True, "formal_acceptance": False,
        "source_snapshot_commit": PACKET_PIN, "lean_source_commit": LEAN_PIN,
        "frozen_input_bindings": [binding(manifest_path), binding(audit_path),
                                  binding(WORKSPACE / "e107-case373-preflight-82f0/staging-manifest.json")],
        "primary_sources": primary,
        "corroborating_unpinned_manual": {
            "url": "https://lean-lang.org/doc/reference/latest/Namespaces-and-Sections/",
            "observed_sections": ["6.1 Namespaces", "6.1.1 Namespaces and Section Scopes"],
            "use": "Explanatory only; exact compiler-source pin above controls this design review."},
        "representatives_read_completely": representatives,
        "metadata_coverage": {"sources": 52, "reducers": 16, "leaf_solution_declarations": 36,
                              "provider_edges": 51, "prior_exact_once_case_coverage": [0, 990],
                              "all_36_leaf_bodies_reread_in_this_review": False},
        "findings": [
            {"topic": "Declaration naming", "source": "DeclModifiers.mkDeclName",
             "finding": "For a non-_root_ declaration, the complete syntactic name is appended to the current namespace. Thus OMA.solution under E107ClosureLeafXX receives the kernel declaration name E107ClosureLeafXX.OMA.solution.",
             "status": "Pinned source inference; actual wrapped elaboration not run."},
            {"topic": "Original canonical API references", "source": "ResolveName.resolveUsingNamespace and resolveGlobalName",
             "finding": "Resolution tests complete candidate declaration/alias names in successive surrounding namespaces, then the exact qualified global name. Creating E107ClosureLeafXX.OMA does not alone hide global OMA.R_... declarations. The inspected sources create no wrapper-local OMA.R_... declaration or alias that could intercept those references.",
             "status": "Pinned source inference on two actual leaf patterns; all future copies still require independent exact-type checks."},
            {"topic": "Private trace data", "source": "DeclModifiers.applyVisibility and ResolveName.resolvePrivateName",
             "finding": "The wrapper also changes the namespace used for each private table/block declaration. Unqualified uses can resolve through surrounding namespaces to the local private declarations. Their numeric data and proof tokens can remain byte-preserved, but original .olean objects cannot be reused as objects of the wrapped sources.",
             "status": "Fresh module elaboration and independent kernel replay are mandatory."},
            {"topic": "Module names versus namespaces", "source": "Lean manual section6.1 plus explicit declaration naming implementation",
             "finding": "Distinct module paths and distinct namespace labels are separate requirements. Keep original imports outside the wrapper and route them to the same hash-pinned canonical/introduced reducer modules; give each validation-only leaf a unique module path and unique E107ClosureLeafXX namespace."},
            {"topic": "Full proof composition", "source": "Frozen source manifest and prior source audit",
             "finding": "The 36 predicted unique leaf exports can supply the 51 audited provider edges through 11 intermediate reducers, four quadrant reducers and the root reducer. Reducer public names are already distinct. The final result must explicitly check the original canonical H2 with no unfilled range premises.",
             "status": "Composition design only; no final term generated or checked."},
        ],
        "assembly_boundary": {"reducers_unchanged": True, "root_main": root["theorem"],
                              "exact_final_target": root["target"],
                              "planned_unique_leaf_exports": planned_exports,
                              "original_stock_checks_replaced": False,
                              "global_OMA_solution_must_not_be_exported_by_wrapped_leaf_modules": True},
        "future_copy_rules": [
            "Use an exact independently bound original or separately reviewed module-documentation-only copy. Preserve the complete original import prefix and attribution text.",
            "Insert only a fresh namespace command before the first original declaration and its matching end after the last declaration; record exact insertion offsets and inverse byte equality. Do not wrap imports or silently qualify/rewrite original proof identifiers.",
            "Existing ordinary /- credit comments still need the separately reviewed module-documentation treatment before warnings-as-errors. The namespace wrapper is not a substitute for that fix.",
            "Do not import any unwrapped OMA.solution leaf into the validation-only combined closure; original stock-check modules remain isolated and unchanged.",
            "Keep all private data, options, theorem statements, tactics and actual decide +kernel calls byte-identical modulo the reviewed namespace/doc insertion envelope.",
            "If any actual source uses _root_.OMA.solution, namespace/section commands, aliases, local instances or name-sensitive elaboration not present in these representatives, stop and review that exact source rather than generalize this inference."
        ],
        "required_future_gates": [
            "Fresh scope ownership and independent review of each copy transform before any source generation or CI.",
            "Preserve the original isolated stock checks on all exact target files, canonical ancestor identities, runtime/checker pins, and native resource limits.",
            "Strictly compile every wrapped source under its new unique module path, then run a fresh independent kernel replay against the exact introduced/canonical ancestor closure.",
            "Check every unique leaf export against its exact original public target type and audit its actual axioms; do not treat an unchanged textual theorem type as sufficient name-resolution evidence.",
            "Check import/coverage metadata: all52 sources, all51 provider edges, all36 disjoint leaf intervals and indices0through989 exactly once; all16 reducer main types must agree with the provider mapping.",
            "Freshly compile/kernel-check the assembled final theorem, independently check the exact original canonical H2, and audit the final theorem axioms. No residual range/core/donor assumptions may remain.",
            "Treat stock publication size/runtime and single-file packaging as separate unresolved constraints; modular research acceptance would not itself be a registered stock verdict."
        ],
        "smallest_smoke_design": {
            "first_stage": "After the separately claimed Case255 gate passes, one validation-only wrapper of leaf05 can test exact naming and unchanged canonical API/private data resolution against its actual parent type.",
            "second_stage": "A collision-discharge test needs a second distinct wrapped leaf and a fresh module importing both; compile both original targets in their own stock contexts first. Do not infer simultaneous import success from a single wrapper.",
            "smallest_two_from_metadata": [{"id": r["id"], "range_half_open": r["range"], "bytes": r["bytes"], "source_sha256": r["sha256"]} for r in shortest],
            "total_original_leaf_bytes_for_metadata_pair": sum(r["bytes"] for r in shortest),
            "second_smallest_body_inspected": False,
            "no_smoke_claim_or_source_or_job_created": True},
        "limitations": [
            "This review proves neither a wrapped leaf nor any new case. It predicts name resolution from the exact pinned implementation and two original source bodies.",
            "The all36 export-name fact comes from already authenticated source metadata; this bounded pass did not download or reread17.2MB of sources.",
            "All36 new module objects must be regenerated. Source-text preservation does not imply byte-identical proof terms or formal acceptance.",
            "Total elaboration, kernel replay, import memory, final-assembly time and stock publication size remain unmeasured."
        ],
        "credits": "All original attribution blocks remain untouched. Original source freeze/packaging n2xr/l8f5 and W9061580/W9061629, b95b,92ea,a639,3823,7759 plus every credited selection/classification/solver/resolution/certificate contributor retain credit."
    }
    out = HERE / "namespace-closure-design.json"
    out.write_bytes((json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode())
    print(json.dumps(binding(out), sort_keys=True))


if __name__ == "__main__":
    main()
