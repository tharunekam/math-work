"""Emit the dependency-first 512-row H2 certificate, without invoking Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
PARTITION = HERE.parent
TARGET = PARTITION.parents[1]
PROGRESS = TARGET.parent
SOUND = PROGRESS / "erdos1052-soundness"
FORMAL = PROGRESS / "erdos-charge-formal"
LAYOUT = TARGET / "compact" / "block4096"
PROOF_NAMESPACE = "Erdos1052ChargeCertificate"
REGISTRATION = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2"
PLAN = PARTITION / "HIERARCHICAL-PARTITIONS.json"
PLAN_SHA = "318e49e2bdb9b9aa7c5e2ee76c14d8f58dbdafb34088a317adda97d4021f24e6"
FOUNDATION = SOUND / "FiniteChargeSoundStrictFusedCutoffLog.lean"
FOUNDATION_SHA = "a9ab942685cc628ac32ac4e2d3fcd0d3e48580f6c298163427cbbbe400b17c9c"
H2_SHA = "680c94e596ac8a61de6e04b46a1d9b0d26321e552527439684d02b2fd4879438"
GENERIC = [
    LAYOUT / "ChargeWitnessData.lean.inc", LAYOUT / "ChargeDecoder.lean.inc",
    LAYOUT / "CompactCompositeDivisors.lean.inc", FORMAL / "MersenneGuard.lean.inc",
    SOUND / "ChargeBudgetCrossFused.lean.inc", TARGET / "review" / "ChargeTraversalNat.lean.inc",
    TARGET / "review" / "ChargeTraversalNatSound.lean.inc", SOUND / "ForceEvaluation.lean.inc",
    SOUND / "ListReplay.lean.inc", SOUND / "CacheReplay.lean.inc",
]
SOURCE_CAP = 524288


def digest(contents):
    return sha256(contents).hexdigest()


def hash_file(path):
    return digest(path.read_bytes())


def strip_audits(source):
    return "\n".join(line for line in source.splitlines() if not line.startswith("#print axioms ")).strip()


def literal_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def balanced_tree(ids):
    if not ids:
        return ".empty"
    mid = len(ids) // 2
    left = balanced_tree(ids[:mid])
    right = balanced_tree(ids[mid + 1:])
    return f"(.node storedAnchor{ids[mid]} {left} {right})"


def load_plan():
    assert hash_file(PLAN) == PLAN_SHA
    raw = json.loads(PLAN.read_bytes())
    selected, = [part for part in raw["partitions"] if part["cap"] == 512]
    assert selected["anchors"] == 54 and selected["root_residual_rows"] == 323
    assert selected["covered_charged_rows"] == 20960 and selected["covered_bits"] == 978910
    rows = selected["components_in_dependency_first_order"]
    by_id = {r["anchor_preorder_id"]: r for r in rows}
    done = set()
    references = []
    for row in rows:
        idx = row["anchor_preorder_id"]
        deps = row["immediate_dependency_ids_in_replay_order"]
        assert idx not in done and len(deps) <= 5 and len(deps) == len(set(deps))
        assert all(d in done and by_id[d]["stage"] < row["stage"] for d in deps)
        assert deps == sorted(deps, key=lambda d: by_id[d]["entry"][-1])
        start = row["entry"][-1]
        previous_end = start
        for dep in deps:
            child = by_id[dep]
            assert previous_end <= child["entry"][-1] < child["terminal_cursor"] <= row["terminal_cursor"]
            previous_end = child["terminal_cursor"]
        assert row["residual_work"]["charge_rows"] <= 512
        done.add(idx)
        references.extend(deps)
    assert len(rows) == len(done) == 55 and rows[-1]["anchor_preorder_id"] == 0
    assert sorted(references) == sorted(done - {0})
    assert rows[-1]["entry"] == [46, 43, 8388608, [5, 13, 17, 31, 43], 0]
    assert rows[-1]["terminal_cursor"] == 978910
    return rows


def inputs():
    assert hash_file(FOUNDATION) == FOUNDATION_SHA
    foundation = FOUNDATION.read_text()
    body, closing, after = foundation.rpartition(f"\nend {PROOF_NAMESPACE}")
    assert closing and not after.strip()
    first, sep, body = body.partition("\n")
    assert sep and first.startswith("import OMAReductions.R_Erdos1052_")
    target_namespace = first.removeprefix("import OMAReductions.")
    target_namespace = "OMA." + target_namespace
    parent = (TARGET / "CANDIDATE-PARENT.lean").read_text()
    assert f"\nnamespace {target_namespace}\n" in parent
    h2 = "def H2 : Prop :=" + parent.split("def H2 : Prop :=", 1)[1].split("\n\n/--", 1)[0]
    assert digest(h2.encode()) == H2_SHA
    parts = [strip_audits(body)] + [strip_audits(path.read_text()) for path in GENERIC]
    return first, target_namespace, h2, "\n\n".join(parts)


def component_declarations(rows):
    chunks = ["""private def checkedChargeAnchor (tree : ChargeAnchorTree) (depth b D : ℕ)
    (factors : List ℕ) (start finish : ℕ)
    (run : replayWithCache tree depth b D factors start = some finish) : ChargeAnchor :=
  ⟨depth, b, D, factors, start, finish,
    replayWithCache_sound tree depth b D factors start finish run⟩"""]
    for row in rows:
        idx = row["anchor_preorder_id"]
        depth, b, D, fs, start = row["entry"]
        finish = row["terminal_cursor"]
        deps = balanced_tree(row["immediate_dependency_ids_in_replay_order"])
        arg = f"dependencies{idx} {depth} {b} {D} {literal_list(fs)} {start}"
        chunks.append(f"private def dependencies{idx} : ChargeAnchorTree :=\n  {deps}")
        chunks.append(f"""set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck{idx} :
    replayWithCache {arg} = some {finish} := by
  decide +kernel""")
        if idx:
            chunks.append(f"private def storedAnchor{idx} : ChargeAnchor :=\n"
                          f"  checkedChargeAnchor {arg} {finish} componentCheck{idx}")
        else:
            chunks.append(f"private theorem cachedRootSupported :\n"
                          f"    Supported {depth} {b} {D} ({literal_list(fs)} : List ℕ).toFinset :=\n"
                          f"  replayWithCache_sound {arg} {finish} componentCheck0")
    return "\n\n".join(chunks)


def generate(mode, output, rows, source_inputs):
    actual_import, target_namespace, h2, base = source_inputs
    if mode == "exact":
        header = actual_import
    else:
        header = f"import Mathlib\n\nnamespace {target_namespace}\n{h2}\nend {target_namespace}"
    pieces = [header, base, component_declarations(rows), f"end {PROOF_NAMESPACE}",
              f"theorem OMA.solution : {target_namespace}.H2 :=\n"
              f"  {PROOF_NAMESPACE}.targetOfSupported {PROOF_NAMESPACE}.cachedRootSupported"]
    if mode == "fixture":
        pieces.append("#print axioms OMA.solution")
    source = "\n\n".join(pieces) + "\n"
    encoded = source.encode()
    assert len(encoded) < SOURCE_CAP
    assert not re.search(r"\b(?:sorry|admit|native_decide|unsafe|partial|axiom|run_tac)\b|#eval|implemented_by", source)
    public = re.findall(r"^(?:def|abbrev|theorem|lemma|inductive|structure|instance)\s+(\S+)", source, re.M)
    assert public == (["OMA.solution"] if mode == "exact" else ["H2", "OMA.solution"])
    assert len(re.findall(r"^private theorem componentCheck\d+ :", source, re.M)) == 55
    assert len(re.findall(r"^private def storedAnchor\d+ :", source, re.M)) == 54
    assert len(re.findall(r"^private def dependencies\d+ :", source, re.M)) == 55
    directives = [l for l in source.splitlines() if re.match(r"^\s*#[A-Za-z]", l)]
    assert directives == ([] if mode == "exact" else ["#print axioms OMA.solution"])
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(encoded)
    assert output.read_bytes() == encoded
    return {"mode": mode, "path": str(output), "bytes": len(encoded), "sha256": digest(encoded),
            "public_declarations": public, "kernel_component_checks": 55, "anchored_states": 54,
            "largest_dependency_tree": max(len(r["immediate_dependency_ids_in_replay_order"]) for r in rows),
            "actual_target": target_namespace + ".H2", "status": "Generated source pending kernel verification."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("exact", "fixture", "both"), default="both")
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    rows = load_plan()
    source_inputs = inputs()
    modes = ("exact", "fixture") if args.mode == "both" else (args.mode,)
    output_dir = args.output_dir.resolve()
    result = []
    for mode in modes:
        filename = REGISTRATION + ".lean" if mode == "exact" else "HierarchicalCap512Fixture.lean"
        result.append(generate(mode, output_dir / mode / filename, rows, source_inputs))
    report = {"plan_sha256": PLAN_SHA, "fixture_h2_sha256": H2_SHA,
              "source_inputs": {str(p.relative_to(PROGRESS)): hash_file(p) for p in [FOUNDATION, *GENERIC]},
              "emitted": result, "generator_sha256": hash_file(Path(__file__))}
    (output_dir / f"GENERATION-{args.mode}.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
