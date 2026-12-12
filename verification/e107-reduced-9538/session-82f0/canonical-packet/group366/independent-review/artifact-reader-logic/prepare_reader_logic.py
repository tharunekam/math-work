"""Expand the accepted reader for Group366; sess-20261211-2255-82f0.

Produces an intentionally unbound, unexecuted reader for independent review.
Only exact auditable substitutions are made to the accepted Case373 reader.
"""
from pathlib import Path
from datetime import datetime, timezone
import ast
import difflib
import hashlib
import json

HERE = Path(__file__).resolve().parent
REPO = Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
BASE = REPO / 'verification/e107-reduced-9538/session-82f0/canonical-packet/case373/independent-review/artifact-reader/audit_artifact.py'
OUT = HERE / 'artifact-reader-logic'
old = BASE.read_bytes()
assert hashlib.sha256(old).hexdigest() == '46a694b701cc9fc9367a6e4c3f71bf57acf279e149d4f62919f48b8943edaea7'
text = old.decode()
changes = []

def change(label, before, after, count=1):
    global text
    assert text.count(before) == count, (label, text.count(before), count)
    text = text.replace(before, after)
    changes.append({'label': label, 'old': before, 'new': after, 'occurrences': count})

change('scope routing labels', 'case373', 'group366', text.count('case373'))
change('scope display label', 'Case373', 'Group366', text.count('Case373'))
change('actual workflow step name', 'Check the exact Group366 chain with both gates', 'Check Group366 originals and exact namespace closure')
change('unbound run placeholder', 'RUN = 48942979994', 'RUN = 0')
change('unbound head placeholder', 'HEAD = "0441ed776c053db294c617203e41fa13f69db518"', 'HEAD = "0000000000000000000000000000000000000000"')
change('unbound workflow placeholder', 'WORKFLOW = 450800285', 'WORKFLOW = 0')
change('unbound job placeholder', 'JOB = 150532116969', 'JOB = 0')
change('reviewed Group366 driver pin', '40d18071547cd1cf5dd71e2107dda8015dfd65e9f750f21d62ae901dd120003a', '650f077b321b8895995b307680ec6b2c160eab4ab282f90c52e37f3df29e2dee')
change('reviewed Group366 request pin', '65309ae382eef5a95a51cda268aa56441247b023c744217fe795bea60a732795', 'bbae77612ed2dd2d9b2f9612b36573f46a7271ce92ed29c38310d24706e5885b')
change('reviewed Group366 workflow pin', '84a72851bb8b2871153a729846e1bf68f495c1a5a3e2a6ae2ec903af0436bbc5', 'b77499d90d47675d2809f86504b12ac40a258e717a3e657d1adcfb067a115c4b')
node = next(node for node in ast.parse(text).body if isinstance(node, ast.FunctionDef) and node.name == 'expected_audit')
old_function = ast.get_source_segment(text, node)
new_function = '''def expected_audit(audit):
    lines = ["import " + name for name in audit["imports"]]
    lines.extend(["", "/-! Exact Group366 " + audit["id"] + " public type and axiom contracts. -/", ""])
    lines.extend("example : " + row["type"] + " := " + row["term"] for row in audit["examples"])
    lines.append("")
    for name in audit["axiom_names"]:
        lines.extend(["#check " + name, "#print axioms " + name])
    return ("\\n".join(lines) + "\\n").encode()'''
change('four separately generated exact audits', old_function, new_function)
change('unconditional group flag initially false',
       '"new_lean_execution": False, "root_problem_proved": False,',
       '"new_lean_execution": False, "root_problem_proved": False, "group366_closed": False,')

old_inventory = '''            stages = request["stages"]
            need([s["id"] for s in stages] == ["root", "quadrant", "intermediate", "leaf"]
                 and summary["candidate_sources"] == stages, "Candidate inventory differs")'''
new_inventory = '''            stages = request["stages"]
            validation_sources = request["validation_sources"]
            audits = request["audits"]
            all_sources = stages + validation_sources
            need([s["id"] for s in stages] == ["root", "quadrant", "intermediate", "leaf10", "leaf11", "leaf12"]
                 and summary["candidate_sources"] == stages, "Candidate inventory differs")
            need([s["expected"]["type"] for s in stages] == ["reduction"] * 3 + ["step"] * 3
                 and [s["hypothesis_count"] for s in stages] == [4, 4, 3, 0, 0, 0], "Original stock kinds or premises differ")
            need([s["id"] for s in validation_sources] == ["wrapper10", "wrapper11", "wrapper12", "close_group"]
                 and summary["validation_sources"] == validation_sources, "Native-only source inventory differs")
            need(request["native_seed_stock_stage"] == "leaf12" and request["proof_source_cap_bytes"] == 524288,
                 "Canonical seed anchor or source cap differs")
            need(summary["group366_closed"] is True, "Complete receipt does not close the exact group")
            need(stages[0]["imports"] == [request["canonical"][-1]["module"]]
                 and stages[1]["imports"] == [stages[0]["module"]]
                 and stages[2]["imports"] == [stages[1]["module"]]
                 and all(s["imports"] == [stages[2]["module"]] for s in stages[3:]),
                 "Original sibling import graph differs from the independent exact contract")
            need(all(s["imports"] == [stages[2]["module"]] for s in validation_sources[:3])
                 and validation_sources[3]["imports"] == [s["module"] for s in validation_sources[:3]],
                 "Namespace wrapper or closure imports an original sibling")
            need([s["target"] for s in validation_sources[:3]] == [s["expected"]["target"] for s in stages[3:]]
                 and validation_sources[3]["target"] == stages[2]["expected"]["target"]
                 and validation_sources[3]["hypothesis_count"] == 0,
                 "Wrapper targets or unconditional group conclusion differ")
            need([a["id"] for a in audits] == ["leaf10", "leaf11", "leaf12", "combined"]
                 and [a["imports"] for a in audits] == [[s["module"]] for s in stages[3:]]
                 + [[validation_sources[3]["module"]]], "Original and combined audits are not isolated")
            need(len({s["id"] for s in all_sources}) == len(all_sources) == 10
                 and len({s["module"] for s in all_sources}) == 10, "Duplicate exact source identity")'''
change('six stock sources and four isolated native-only sources', old_inventory, new_inventory)
change('distinct validation input paths and unchanged per-file cap',
'''            for row in stages:
                need(fingerprint("inputs/candidates/" + row["path"]) == pin_of(row),
                     "Exact candidate source differs")''',
'''            for row in stages:
                need(fingerprint("inputs/candidates/" + row["path"]) == pin_of(row),
                     "Exact candidate source differs")
            for row in validation_sources:
                rel = row["module"].replace(".", "/") + ".lean"
                need(fingerprint("inputs/validation/" + rel) == pin_of(row),
                     "Exact validation-only source differs")
            need(all(row["bytes"] <= 524288 for row in all_sources), "Source cap exceeded")''')
change('34 unique raw commands',
       'need(len(commands) == 14 and len({c["label"] for c in commands}) == 14, "Incomplete command inventory")',
       'need(len(commands) == 34 and len({c["label"] for c in commands}) == 34, "Incomplete command inventory")')
change('all six stock stage records',
       'need(set(summary["stock"]) == {"root", "quadrant", "intermediate", "leaf"}, "Incomplete stock stage inventory")',
       'need(set(summary["stock"]) == {"root", "quadrant", "intermediate", "leaf10", "leaf11", "leaf12"}, "Incomplete stock stage inventory")')
change('independent fixed sibling ancestor closures, without executing the driver helper',
'''                expected_modules = request["canonical"] + stages[:index]
                need(set(state["modules"]) == {r["module"] for r in expected_modules},
                     "Wrong stock prerequisite closure")''',
'''                # The independently pinned graph has exactly three common reductions.
                # Earlier sibling proofs are never ancestors of a later sibling.
                expected_modules = request["canonical"] + stages[:min(index, 3)]
                need(set(state["modules"]) == {r["module"] for r in expected_modules},
                     "Wrong stock prerequisite closure")
                need(state["ancestor_modules"] == [r["module"] for r in expected_modules],
                     "Recorded ancestor order differs from the independent exact closure")''')
change('four audits included in the canonical-disjoint module inventory',
       'candidate_modules = {row["module"] for row in stages} | {request["audit"]["module"]}',
       'candidate_modules = {row["module"] for row in all_sources} | {audit["module"] for audit in audits}')
change('explicit last-stock canonical object anchor',
'''                original_objects = object_set("stock-modules/" + rel)
                expected_seed =''',
'''                original_objects = object_set("stock-modules/" + rel)
                anchor = summary["stock"]["leaf12"]["modules"][module]
                need(anchor["source"] == pin_of(row) and anchor["objects"] == original_objects,
                     "Canonical seed is not bound to the last original stock leaf")
                expected_seed =''')

old_audit = '''            audit = request["audit"]
            audit_bytes = expected_audit(request)
            native_rows = stages + [{"id": "audit", "module": audit["module"],
                                    "imports": [stages[3]["module"]], **fp_bytes(audit_bytes)}]
            need(len(audit["examples"]) == 4 and len(audit["axiom_names"]) == 8
                 and len(set(audit["axiom_names"])) == 8, "Wrong exact audit contract")
            need(summary["generated_audit"] == {"source": fp_bytes(audit_bytes), "contract": audit},
                 "Generated contract differs")
            need(set(summary["native"]) == {r["module"] for r in native_rows}, "Incomplete native module inventory")'''
new_audit = '''            native_rows = list(all_sources)
            audit_by_module, audit_bytes_by_module = {}, {}
            generated_audits = {}
            for index, audit in enumerate(audits):
                audit_bytes = expected_audit(audit)
                expected_names = 8 if index < 3 else 4
                need(len(audit["examples"]) == 4 and len(audit["axiom_names"]) == expected_names
                     and len(set(audit["axiom_names"])) == expected_names, "Wrong exact audit contract")
                need(audit["module"] not in audit_by_module and NAME.fullmatch(audit["module"])
                     and all(NAME.fullmatch(name) for name in audit["axiom_names"]), "Invalid or duplicate audit identity")
                audit_by_module[audit["module"]] = audit
                audit_bytes_by_module[audit["module"]] = audit_bytes
                generated_audits[audit["id"]] = {"source": fp_bytes(audit_bytes), "contract": audit}
                native_rows.append({"id": "audit-" + audit["id"], "module": audit["module"],
                                    "imports": audit["imports"], **fp_bytes(audit_bytes)})
            need(summary["generated_audits"] == generated_audits, "Generated contracts differ")
            need(len(native_rows) == len({r["module"] for r in native_rows}) == 14
                 and set(summary["native"]) == {r["module"] for r in native_rows}, "Incomplete native module inventory")
            need(sum(len(audit["examples"]) for audit in audits) == 16
                 and sum(len(audit["axiom_names"]) for audit in audits) == 28, "Complete type/axiom inventory differs")'''
change('four exact generated audit byte strings and complete14-module closure', old_audit, new_audit)
change('six stock command labels and per-audit report accumulators',
'''            expected_labels = ["stock-root", "stock-quadrant", "stock-intermediate", "stock-leaf"]
            public_reports = None''',
'''            expected_labels = ["stock-" + row["id"] for row in stages]
            public_reports, reports_by_audit = [], {}
            audit_message_count = 0''')
change('select current independently generated audit per module',
'''                if row["id"] != "audit":
                    need(state["axiom_reports"] == [], "Original source has an unexpected report")
                else:
                    need(source == audit_bytes, "Expected-type audit source changed")''',
'''                if module not in audit_by_module:
                    need(state["axiom_reports"] == [], "Original source has an unexpected report")
                else:
                    audit = audit_by_module[module]
                    audit_bytes = audit_bytes_by_module[module]
                    need(source == audit_bytes, "Expected-type audit source changed")''')
change('exact16/16/16/8 source-positioned message counts',
       'need(len(messages) == 16, "Expected eight actual checks and eight axiom reports")',
'''need(len(messages) == 2 * len(audit["axiom_names"]), "Expected exact checks and axiom reports for this audit")
                    audit_message_count += len(messages)''')
change('retain28 ordered reports with their isolated audit identities',
       'public_reports = [{"name": r["name"], "axioms": r["axioms"]} for r in reports]',
'''reports_by_audit[audit["id"]] = [{"name": r["name"], "axioms": r["axioms"]} for r in reports]
                    public_reports.extend({"audit_id": audit["id"], "audit_module": module,
                                           "name": r["name"], "axioms": r["axioms"]} for r in reports)''')
change('complete56-message and28-report requirement',
'''            need([c["label"] for c in commands] == expected_labels, "Actual command order differs")
            report.update(''',
'''            need([c["label"] for c in commands] == expected_labels, "Actual command order differs")
            need(audit_message_count == 56 and len(public_reports) == 28
                 and list(reports_by_audit) == ["leaf10", "leaf11", "leaf12", "combined"],
                 "Incomplete ordered isolated/combined public audit coverage")
            report.update(''')
change('precise accepted group scope and observed expanded inventory',
'''                status="Authenticated genuine canonical root/quadrant/intermediate/group366 acceptance with other range premises explicit",
                stock_stages=4, strict_compiler_passes=5, independent_kernel_passes=5,
                exact_type_checks=4, public_axiom_reports=public_reports,''',
'''                status="Authenticated six genuine stock stages and independent namespace-wrapper composition of exact quadrant.H2 for cases366 through375; other quadrant and root premises remain explicit",
                group366_closed=True, stock_stages=6, strict_compiler_passes=14, independent_kernel_passes=14,
                exact_type_checks=16, public_axiom_reports=public_reports,
                public_axiom_reports_by_audit=reports_by_audit, source_positioned_audit_messages=audit_message_count,
                stock_ancestor_modules={row["id"]: summary["stock"][row["id"]]["ancestor_modules"] for row in stages},''')
change('include all ten exact source identities in the result',
       'source_sha256={r["id"]: r["sha256"] for r in stages},',
       'source_sha256={r["id"]: r["sha256"] for r in all_sources},')

new = text.encode()
inverse = text
for row in reversed(changes):
    assert inverse.count(row['new']) == row['occurrences'], row['label']
    inverse = inverse.replace(row['new'], row['old'])
assert inverse.encode() == old
def sites(data):
    return sum(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'need'
               for node in ast.walk(ast.parse(data)))
assert sites(old) == 100 and sites(new) >= 100
ast.parse(new)
assert ast.dump(ast.parse(inverse)) == ast.dump(ast.parse(old))
def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}
assert not OUT.exists(), 'Do not overwrite a frozen logic packet'
OUT.mkdir()
(OUT / 'audit_artifact.case373.py').write_bytes(old)
(OUT / 'audit_artifact.unbound.py').write_bytes(new)
(OUT / 'prepare_reader_logic.py').write_bytes(Path(__file__).read_bytes())
diff = ''.join(difflib.unified_diff(old.decode().splitlines(True), text.splitlines(True),
                                  fromfile='accepted-Case373/audit_artifact.py', tofile='unbound-Group366/audit_artifact.py'))
(OUT / 'reader-expansion.diff').write_bytes(diff.encode())
report = {'schema': 'e107-group366-reader-logic-expansion-v1', 'session_id': 'sess-20261211-2255-82f0',
          'observed_utc': datetime.now(timezone.utc).isoformat(), 'status': 'UNBOUND_PENDING_ROOT_REVIEW_NOT_EXECUTED',
          'accepted_case373_reader': fp(old), 'unbound_group366_reader': fp(new), 'changes': changes,
          'exact_inverse_restores_accepted_bytes_and_ast': True,
          'original_static_need_sites': sites(old), 'expanded_static_need_sites': sites(new),
          'expected_inventory': {'stock_stages': 6, 'native_only_sources': 4, 'generated_audits': 4,
                                 'strict_compiler_fresh_kernel_pairs': 14, 'type_examples': 16,
                                 'ordered_axiom_reports': 28, 'positioned_audit_messages': 56, 'raw_commands': 34},
          'ancestry_review': 'Independent fixed graph canonical6 plus zero/one/two/three/three/three common reduction ancestors; not the driver helper.',
          'unchanged_checks': ['original API and ZIP digest/origin', 'every original result checksum/member and raw stream',
                               'all104 trusted source bindings', 'official runtime/package/lock and before/after invariance',
                               'strict command argv/cwd/timeouts/exit/raw resources', 'actual import object and all sidecar hashes',
                               'fresh kernel command/stdout', 'generated exact type-source bytes', 'ordered source-positioned allowed-axiom outputs'],
          'actual_run_ids_bound': False, 'reader_executed': False, 'artifact_downloaded': False,
          'new_lean_execution': False, 'group_proved': False, 'all_990_proved': False, 'publication_performed': False}
(OUT / 'reader-expansion.json').write_bytes((json.dumps(report, indent=2, sort_keys=True) + '\n').encode())
paths = [path for path in sorted(OUT.iterdir()) if path.is_file()]
manifest = {'session_id': 'sess-20261211-2255-82f0', 'status': report['status'],
            'files': [{'path': str(path.relative_to(REPO)), **fp(path.read_bytes())} for path in paths]}
(OUT / 'staging-manifest.json').write_bytes((json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({'reader': fp(new), 'expansion': fp((OUT / 'reader-expansion.json').read_bytes()),
                  'manifest': fp((OUT / 'staging-manifest.json').read_bytes()),
                  'changes': len(changes), 'need_sites': sites(new)}))
