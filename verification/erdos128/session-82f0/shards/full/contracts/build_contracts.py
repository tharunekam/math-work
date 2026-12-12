#!/usr/bin/env python3
"""Reconstruct independent literal leaf guards; never run Lean or write Git objects."""
from pathlib import Path
from fractions import Fraction
import ast
import datetime
import gzip
import hashlib
import importlib.util
import io
import json
import re
import sys
import tarfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[6]
P = ROOT / "verification/erdos128/session-82f0"
OUT = Path(__file__).resolve().parent
SOURCE = "7098ae7a2503e3ad94f5013b83c111c1f370e481"
TREE = "8b502ce5223ee1b289d637bf495dc88589c251d4"
BASE = "8760d5b203650dc2c82b91daa45cc6aacd47cc30"


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def read_exact(path, sha):
    data = path.read_bytes()
    assert binding(data)["sha256"] == sha, str(path)
    return data


def rel(path):
    return str(path.relative_to(ROOT))


def integer(x):
    return str(x) if x >= 0 else "(" + str(x) + ")"


def tab(xs):
    return "tab [" + ", ".join(xs) + "]"


def rowtext(rows):
    return tab([tab([integer(x) for x in row]) for row in rows])


def betatext(values):
    return tab([integer(x) for x in values])


graph_path = P / "review/rational-squares/independent_square_review.py"
graph_raw = read_exact(graph_path, "9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af")
spec = importlib.util.spec_from_file_location("independent_graph_for_guards", graph_path)
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
assert g.LABELS == tuple(range(1, 13)) + (14,)
assert g.HEAVY == frozenset((1, 2, 3, 4, 5, 6, 7, 9)) and len(g.MAXIMAL) == 20

packet_path = P / "search/full-2-5/full-2-5-compressed.json"
packet_raw = read_exact(packet_path, "41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943")
packet = json.loads(packet_raw)
assert packet["alpha"] == "2/5" and packet["orientation"] == []
paths = []
split_count = 0


def walk(node, path):
    global split_count
    if node[0] == "b":
        assert len(node) == 5
        _, normal, rhs, ge, le = node
        assert len(normal) == 13 and all(type(x) is int and x in (0, 1) for x in normal)
        assert Fraction(rhs) == Fraction(1, 2)
        mask = sum(x << i for i, x in enumerate(normal))
        split_count += 1
        walk(ge, path + [(mask, 1)])
        walk(le, path + [(mask, -1)])
    else:
        assert node[0] == "q"
        paths.append(path)


walk(packet["tree"], [])
assert len(paths) == 1694 and split_count == 1693

workload_path = P / "review/full-explicit-static-workload.json.gz"
workload_raw = read_exact(workload_path, "6174537f12fedfa3eedd9b4a8b479fdd3ab6e079afd7fa268f3b6bebb225118a")
decoded_workload = gzip.decompress(workload_raw)
assert binding(decoded_workload)["sha256"] == "4891d179dbdfb9304ccf157a64ab30f9686d5942c82431211b05b522057c249d"
assignments = json.loads(decoded_workload)["proposal_16_balanced_shards"]
assert [s["shard"] for s in assignments] == list(range(16))
assert sorted(i for s in assignments for i in s["leaf_ids"]) == list(range(1694))
assert all(s["leaf_ids"] == sorted(set(s["leaf_ids"])) for s in assignments)

manifest_path = P / "review/full-explicit-full-v2-archive-manifest.json.gz"
manifest_raw = read_exact(manifest_path, "9d699fee59d479d00b223c65ec68056091518b0daf653f8e0d6b2de4b54a0339")
decoded_manifest = gzip.decompress(manifest_raw)
assert binding(decoded_manifest)["sha256"] == "71b8e02b1a44cbbcf53be12d2c6edf6943a8e1cf0616633aa7108a8cc1620cbe"
manifest = json.loads(decoded_manifest)
entries = {f["path"]: f for f in manifest["files"]}
assert len(entries) == 1750
archive_path = P / "review/full-explicit-full-v2-sources.tar.gz"
archive_raw = read_exact(archive_path, "92dd5c7a7e3163b1038fcecc20199105233b0be592fdcb71f2ce33f6e9acb5e6")
base_rows = [[-x for x in g.bits(mask)] for mask in g.MAXIMAL]
base_rows += [[int(label in g.HEAVY) for label in g.LABELS]]
base_betas = [-16] * 20 + [20]
adj = [[int((min(i, j), max(i, j)) in g.EDGES) for j in range(13)] for i in range(13)]
rows_by_leaf = {}
betas_by_leaf = {}
leaf_records = {}
seen = set()
with tarfile.open(fileobj=io.BytesIO(archive_raw), mode="r|gz") as archive:
    for member in archive:
        assert member.isreg() and member.name in entries and member.name not in seen
        seen.add(member.name)
        entry = entries[member.name]
        raw = archive.extractfile(member).read()
        actual = binding(raw)
        assert actual["bytes"] == entry["bytes"] and actual["sha256"] == entry["sha256"]
        assert actual["git_blob"] == entry["git_blob_sha1"]
        if entry["kind"] != "leaf":
            continue
        i = entry["leaf_index"]
        path = paths[i]
        assert entry["signed_path"] == [list(x) for x in path]
        rows = base_rows + [[sign * ((mask >> j) & 1) for j in range(13)] for mask, sign in path]
        betas = base_betas + [20 * sign for _, sign in path]
        assert entry["rows"] == len(rows) == 21 + len(path)
        text = raw.decode("utf-8")
        emitted_rows = ast.literal_eval(re.search(r"\{ row := (.*?)\n    beta", text, re.S).group(1).replace("tab ", ""))
        emitted_betas = ast.literal_eval(re.search(r"beta := tab (\[[^\n]*\])", text).group(1))
        assert emitted_rows == rows and emitted_betas == betas, i
        chain = "d1BaseSystem"
        for mask, sign in path:
            if sign == 1:
                chain = "(" + chain + ".append (maskNormal " + str(mask) + ") 20)"
            else:
                chain = "(" + chain + ".append (fun i => -maskNormal " + str(mask) + " i) (-20))"
        actual_chain = re.search(r"def system : LinearSystem \d+ := (.*)\n", text).group(1)
        assert actual_chain == chain, i
        assert "theorem sound (w : W)" in text and "theorem checked : CheckLeaf system d1Graph data" in text
        rows_by_leaf[i], betas_by_leaf[i] = rows, betas
        leaf_records[i] = {"leaf_id": i, "module": entry["module"], "path": member.name,
                           **actual, "rows": len(rows), "signed_path": path}
assert seen == set(entries) and sorted(leaf_records) == list(range(1694))

old_left_path = P / "shards/requests/sibling-left.expected.lean"
old_left_raw = read_exact(old_left_path, "60896b7274e2730148fe3f7c9a4c74d7c7ee2955af5976cc6eb2f44d8f3df9e2")
old_left = old_left_raw.decode()
split = "private def literalHolds" + old_left.split("private def literalHolds", 1)[1].rsplit("end E128Expected82f0", 1)[0]
header = """/- Independent literal full-threshold leaf contracts. Each leaf retains its
entire exact signed path. The common finite graph and all hypotheses are
reconstructed independently from the authenticated rational certificate.
This shard alone does not prove the full donor or registered target. -/
set_option autoImplicit false
namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact
private def tab {α : Type} (xs : List α) : Fin xs.length → α := fun i => xs.get i
"""
conclusion = """∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (expectedAdj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25"""


def theorem(i, name, alias=False):
    prefix = "cell" + format(i, "04d")
    module = leaf_records[i]["module"]
    out = f"""theorem {name} (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin {len(rows_by_leaf[i])},
      0 ≤ ∑ i : Fin 13, (((40 * {prefix}Rows row i - {prefix}Betas row : ℤ) : ℝ) * w i)) :
    {conclusion} := by
"""
    if alias:
        out += f"  exact {prefix}_exact_type w hw hrows\n\n"
    else:
        out += f"  have hs : {module}.literalSystem.Holds w := hrows\n"
        out += f"  rw [{module}.system_match] at hs\n"
        out += f"  exact {module}.sound w hw hs\n\n"
    return out


contracts = []
for assignment in assignments:
    sid = "s" + format(assignment["shard"], "02d")
    ids = assignment["leaf_ids"]
    text = "".join("import " + leaf_records[i]["module"] + "\n" for i in ids)
    text += "import E128Session82f0.FullExplicit.Assemble\n\n" + header
    text += "private def expectedAdj : Fin 13 → Fin 13 → ℤ := " + rowtext(adj) + "\n\n"
    names = []
    for i in ids:
        prefix = "cell" + format(i, "04d")
        n = len(rows_by_leaf[i])
        text += f"private def {prefix}Rows : Fin {n} → Fin 13 → ℤ := " + rowtext(rows_by_leaf[i]) + "\n"
        text += f"private def {prefix}Betas : Fin {n} → ℤ := " + betatext(betas_by_leaf[i]) + "\n\n"
        text += theorem(i, prefix + "_exact_type")
        names.extend([leaf_records[i]["module"] + ".checked", leaf_records[i]["module"] + ".sound",
                      "E128Expected82f0." + prefix + "_exact_type"])
    text += theorem(ids[0], "exact_type", alias=True)
    text += split + "end E128Expected82f0\n"
    names += ["E128Session82f0.FullExplicit.split_sound", "E128Expected82f0.split_exact_type"]
    assert text.count("/-") == text.count("-/") and not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text)
    assert len(names) == len(set(names)) == 3 * len(ids) + 2
    target = OUT / (sid + ".expected.lean")
    target.write_bytes(text.encode())
    contracts.append({"id": sid, "path": rel(target), **binding(target.read_bytes()), "leaf_ids": ids,
                      "module": "E128Expected82f0", "theorems": names,
                      "auto_appended_theorem": "E128Expected82f0.exact_type",
                      "first_leaf_repeated_by_exact_type": ids[0],
                      "independent_leaf_contracts": len(ids)})

final_source = P / "review/upstream-audit/full-donor-four-rows.expected-draft.lean"
final_raw = read_exact(final_source, "402cacccfc863f5278b14977a5157e869cfe9277ad40282c981fb122a1875cbc")
final_path = OUT / "final.expected.lean"
final_path.write_bytes(final_raw)
final_record = {"path": rel(final_path), **binding(final_raw), "module": "E128Expected82f0",
                "theorems": ["E128Session82f0.FullExplicit.Baseline.Assembly.core",
                             "E128Session82f0.FullExplicit.Baseline.Assembly.donor",
                             "E128Session82f0.FullExplicit.Baseline.Result.alternateHeavyRow",
                             "E128Expected82f0.original_sparse_type",
                             "E128Expected82f0.four_rows_exact_type"],
                "auto_appended_theorem": "E128Expected82f0.exact_type"}

report = {"reviewed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
          "reviewer": "ChatGPT, OpenAI GPT-6 Astra Pro / audit_upstream_prs",
          "status": "INDEPENDENT_LITERAL_CONTRACTS_SOURCE_REVIEWED_NOT_COMPILED",
          "source_commit": SOURCE, "source_tree": TREE, "published_base_commit": BASE,
          "packet": {"path": rel(packet_path), **binding(packet_raw)},
          "source_archive": {"path": rel(archive_path), **binding(archive_raw)},
          "source_manifest": {"path": rel(manifest_path), **binding(manifest_raw)},
          "static_assignment": {"path": rel(workload_path), **binding(workload_raw)},
          "decoded_assignment_sha256": binding(decoded_workload)["sha256"],
          "independent_graph_source": {"path": rel(graph_path), **binding(graph_raw)},
          "accepted_sibling_guard_template": {"path": rel(old_left_path), **binding(old_left_raw)},
          "generator": {"path": rel(Path(__file__).resolve()), **binding(Path(__file__).read_bytes())},
          "original_labels": list(g.LABELS), "heavy_original_labels": sorted(g.HEAVY),
          "maximal_independent_masks": list(g.MAXIMAL), "ordered_graph_adjacency": adj,
          "exact_leaf_count": 1694, "exact_split_count": 1693, "source_members_rehashed": 1750,
          "leaf_path_table_checks": "Every literal row/beta table and emitted append chain equals independently traversed original rational-certificate paths. No leaf hypotheses were removed or added.",
          "proof_form": "The accepted tiny literal table/graph guard form is repeated per leaf; its only calls are that leaf's system_match and sound. Named axioms include each checked, sound and independent literal guard. The generic split guard is unchanged.",
          "coverage": "The exact frozen sixteen-shard assignment contains every leaf0..1693 exactly once.",
          "shards": contracts, "final": final_record,
          "all_contracts_uncompiled": True, "full_donor_proved": False, "registered_stock_verdict": None}
report_path = OUT / "independent-review.json"
report_path.write_bytes((json.dumps(report, indent=2, sort_keys=True) + "\n").encode())
files = [Path(__file__).resolve(), *[ROOT / c["path"] for c in contracts], final_path, report_path]
staging = {"status": report["status"], "source_commit": SOURCE, "source_tree": TREE,
           "files": [{"path": rel(path), **binding(path.read_bytes())} for path in files]}
stage_path = OUT / "staging-manifest.json"
stage_path.write_bytes((json.dumps(staging, indent=2, sort_keys=True) + "\n").encode())
print(json.dumps({"manifest": {"path": rel(stage_path), **binding(stage_path.read_bytes())},
                  "files": len(files), "total_bytes": sum(f["bytes"] for f in staging["files"]),
                  "leaf_contracts": sum(c["independent_leaf_contracts"] for c in contracts),
                  "shard_contract_bytes": [c["bytes"] for c in contracts], "final": final_record}, indent=2))
