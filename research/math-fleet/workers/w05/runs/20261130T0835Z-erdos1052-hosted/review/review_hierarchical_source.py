"""Read the emitted Lean declarations and independently reconstruct their proof graph."""

from hashlib import sha1, sha256
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
TARGET = HERE.parent
SESSION = TARGET.parent
EMIT = TARGET / "compact/partition/candidate"
BASE = SESSION / "erdos-charge-formal/GenericBlock4096NatFastForcedStrictFusedCutoffLogListCacheAssembly.lean"
PLAN = EMIT.parent / "HIERARCHICAL-PARTITIONS.json"
PARENT = TARGET / "CANDIDATE-PARENT.lean"
PREFIX = "Erdos1052ChargeCertificate"
BOUND = 524288
OPTIONS = "set_option maxHeartbeats 2000000000 in\nset_option maxRecDepth 1000000 in"


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def normalized(text):
    return [line for line in text.splitlines() if line.strip() and not line.startswith("#print axioms ")]


def read_tree(expression, starts):
    tokens = re.findall(r"\(|\)|\.node|\.empty|storedAnchor\d+|\S+", expression)
    # Use a whitespace-free grammar so tokens beyond the constructor expression cannot hide.
    assert "".join(tokens) == "".join(expression.split())
    tokens = iter(tokens)

    def subtree(low, high):
        first = next(tokens)
        if first == ".empty":
            return []
        assert first == "(" and next(tokens) == ".node"
        label = next(tokens)
        assert re.fullmatch(r"storedAnchor\d+", label)
        idx = int(label[len("storedAnchor"):])
        offset = starts[idx]
        assert low < offset < high
        left = subtree(low, offset)
        right = subtree(offset, high)
        assert next(tokens) == ")"
        return left + [idx] + right

    seq = subtree(-1,978911)
    assert next(tokens,None) is None and len(seq)==len(set(seq))
    return seq


def audit():
    published = json.loads((HERE / "publication-handoff/PINS.json").read_bytes())
    exact = EMIT / "exact" / (published["target"]+".lean")
    fixture = EMIT / "fixture/HierarchicalCap512Fixture.lean"
    assert (file_hash(exact),exact.stat().st_size) == ("f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b",433304)
    assert (file_hash(fixture),fixture.stat().st_size) == ("1d92f33af1725a1bfc51b7e441d97ffcd4fb8e2a08f2c265fb3efc5ab37fd473",434714)
    assert file_hash(PLAN) == "318e49e2bdb9b9aa7c5e2ee76c14d8f58dbdafb34088a317adda97d4021f24e6"
    block = [part for part in json.loads(PLAN.read_bytes())["partitions"] if part["cap"]==512][0]
    rows = block["components_in_dependency_first_order"]
    exact_text, fixture_text, parent = exact.read_text(), fixture.read_text(), PARENT.read_text()
    parent_bytes = PARENT.read_bytes()
    parent_blob = sha1(b"blob "+str(len(parent_bytes)).encode()+b"\0"+parent_bytes).hexdigest()
    assert parent_blob=="10ddafaf0e5e54fba768abc5f9d6787fda938f4c"
    h2 = "def H2 : Prop :=" + parent.split("def H2 : Prop :=",1)[1].split("\n\n/--",1)[0]
    ns = published["statement"].removesuffix(".H2")
    fixture_header = f"import Mathlib\n\nnamespace {ns}\n{h2}\nend {ns}"
    exact_header = "import "+published["module"]
    assert exact_text.removeprefix(exact_header+"\n\n") == fixture_text.removeprefix(fixture_header+"\n\n").removesuffix("\n#print axioms OMA.solution\n")
    assert exact_text.startswith(exact_header+"\n\nopen Finset\n")
    assert re.findall(r"^import (.+)$",exact_text,re.M)==[published["module"]]
    assert re.findall(r"^(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure|axiom|instance|class|inductive)\s+(\S+)",exact_text,re.M)==["OMA.solution"]
    assert not re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe|implemented_by|partial|run_tac|elab)\b|^\s*#[A-Za-z]",exact_text,re.M)
    assert re.findall(r"^(?:namespace|end) (\S+)",exact_text,re.M)==[PREFIX,PREFIX]
    assert all(o in OPTIONS.splitlines() for o in re.findall(r"^set_option\s+.*$",exact_text,re.M))

    # Link every definition and theorem in the preceding generic fixture to the
    # actual proof, retaining full expressions and ordinary whitespace on each line.
    body, marker, concrete = exact_text.split("open Finset\n",1)[1].partition("private def checkedChargeAnchor")
    generic = BASE.read_text().split("open Finset\n",1)[1].rsplit("end "+PREFIX,1)[0]
    assert normalized(body)==normalized(generic)
    assert marker
    constructor, d0, tail = concrete.partition("private def dependencies")
    assert constructor.strip() == """(tree : ChargeAnchorTree) (depth b D : ℕ)
    (factors : List ℕ) (start finish : ℕ)
    (run : replayWithCache tree depth b D factors start = some finish) : ChargeAnchor :=
  ⟨depth, b, D, factors, start, finish,
    replayWithCache_sound tree depth b D factors start finish run⟩"""
    assert d0
    blocks, after = (d0+tail).split("\nend "+PREFIX+"\n")
    footer = f"theorem OMA.solution : {published['statement']} :=\n  {PREFIX}.targetOfSupported {PREFIX}.cachedRootSupported"
    assert after.strip()==footer

    concrete_blocks = re.split(r"(?=^private def dependencies\d+ :)",blocks,flags=re.M)
    assert not concrete_blocks.pop(0)
    assert len(concrete_blocks)==len(rows)==55
    stored, edge_counts, sizes = {}, {}, []
    for source, row in zip(concrete_blocks,rows,strict=True):
        idx = row["anchor_preorder_id"]
        sig, options, rest = source.strip().partition("\n\n"+OPTIONS+"\n")
        assert options
        signature, expr = sig.split("\n  ",1)
        assert signature == f"private def dependencies{idx} : ChargeAnchorTree :="
        child_ids = read_tree(expr, stored)
        assert child_ids == row["immediate_dependency_ids_in_replay_order"]
        sizes.append(len(child_ids))
        for child_id in child_ids:
            edge_counts[child_id] = edge_counts.get(child_id,0)+1
        chk, storage = rest.split("\n\n",1)
        depth,b,D,fs,start = row["entry"]
        fs_literal = "["+", ".join(map(str,fs))+"]"
        terminus = row["terminal_cursor"]
        args = f"dependencies{idx} {depth} {b} {D} {fs_literal} {start}"
        assert chk == f"private theorem componentCheck{idx} :\n    replayWithCache {args} = some {terminus} := by\n  decide +kernel"
        if idx:
            assert storage.strip() == f"private def storedAnchor{idx} : ChargeAnchor :=\n  checkedChargeAnchor {args} {terminus} componentCheck{idx}"
            assert idx not in stored and start not in stored.values()
            stored[idx] = start
        else:
            assert row == rows[-1]
            assert storage.strip() == f"private theorem cachedRootSupported :\n    Supported {depth} {b} {D} ({fs_literal} : List ℕ).toFinset :=\n  replayWithCache_sound {args} {terminus} componentCheck0"
    assert set(edge_counts)==set(stored) and set(edge_counts.values())=={1}
    assert sum(sizes)==54 and max(sizes)==5
    native=HERE/"HIERARCHICAL-ANCHOR-INDEPENDENT.json"
    coverage=json.loads(native.read_text())
    assert coverage["inputs_sha256"]["HIERARCHICAL-PARTITIONS.json"]==file_hash(PLAN)
    lint_dir=HERE/"publication-handoff/fork-hierarchical-lint"
    lint=json.loads((lint_dir/"lint.json").read_text())
    evidence=json.loads((lint_dir/"EVIDENCE.json").read_text())
    assert lint["ok"] and not lint["errors"] and lint["target"]==published["statement"]
    assert evidence["proof_sha256"]==file_hash(exact) and evidence["repository"]=="tharunekam/open-math-agents"
    assert evidence["official_attempted"] is False
    report={
        "outcome":"Actual emitted source and independent native partition match. Fork lint passed. Kernel elaboration of the full hierarchical candidate is pending.",
        "exact":{"target":published["statement"],"registration":published["target"],"sha256":file_hash(exact),"bytes":exact.stat().st_size,"cap_bytes":BOUND,
                 "remaining_bytes":BOUND-exact.stat().st_size,"public_declarations":["OMA.solution"],"imports":[published["module"]],"git_blob":evidence["git_blob"]},
        "fixture":{"sha256":file_hash(fixture),"bytes":fixture.stat().st_size,"copied_parent_h2_sha256":sha256(h2.encode()).hexdigest(),
                   "parent_git_blob":parent_blob,"diff":"Only the leading actual parent import is replaced by Mathlib plus the exact H2 copied from the parent. The fixture adds a final axiom query."},
        "definition_identity":{"generic_fixture_sha256":file_hash(BASE),"cache_include_sha256":file_hash(SESSION/"erdos1052-soundness/CacheReplay.lean.inc"),
                               "gate":"Entire generic declaration body including all production witness and divisor literals agrees line for line after omitting blank lines and audit commands."},
        "emitted_declaration_audit":{"component_theorems":len(rows),"ordinary_kernel_decisions":len(rows),"certified_stored_entries":len(stored),
                                     "direct_only_dependency_edges":len(edge_counts),"maximum_dependency_list":max(sizes),"trees_checked_as_strict_cursor_bsts":len(rows),
                                     "dependency_free_components":sizes.count(0),"all_entries_created_after_their_source_proof":True,
                                     "all_entries_referenced_by_only_their_immediate_parent":True,
                                     "certificate_formation":"Each entry is formed through replayWithCache_sound applied to its private, closed concrete equality theorem; every such equality has only decide +kernel. The root stores no entry and derives exact H2 only through its Supported proof."},
        "native_partition_report_sha256":file_hash(native),"ownership_ledger_sha256":coverage["full_coverage"]["ownership_ledger_sha256"],
        "unchanged_fork_lint":{"exit_code":0,"checker_revision":evidence["checker_revision"],"independent_evidence_sha256":file_hash(lint_dir/"EVIDENCE.json")},
        "axiom_status":"Exact source contains no axiom declarations, proof placeholders, runtime proof axioms, tactic extensions or diagnostic commands. The root theorem's transitive axiom list awaits successful kernel elaboration and its official query.",
        "new_full_kernel_result":None,"official_result":None,"submission_or_credit":None,
    }
    out=HERE/"HIERARCHICAL-SOURCE-INDEPENDENT.json"
    out.write_text(json.dumps(report,indent=2)+"\n")
    print(file_hash(out),out)


if __name__ == "__main__":
    audit()
