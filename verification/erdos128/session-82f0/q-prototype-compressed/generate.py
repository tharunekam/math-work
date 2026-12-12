"""Regenerate one compressed q leaf without editing the shared generators.

The selected leaf's rational identity and capacities are checked by the pinned
generator. Previously archived full-packet vector and matrix reviews are bound
explicitly; this script does not claim to rerun either full-packet review.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
GENERATOR = ROOT / "generate_squares_lean.py"
PACKET = ROOT / "compression/alpha-3-8-sos-common-grid.json"
GENERATOR_SHA = "c3c42e6b2f7696eb8362f194a1c046d8293dcc5fdfdc3efe928e93d44f44f9f0"
PACKET_SHA = "977f46ed716f665459aeb2e9f92d0bbd3fb72d6d2f933bd9067c45155be58e80"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    assert digest(GENERATOR) == GENERATOR_SHA
    assert digest(PACKET) == PACKET_SHA
    spec = importlib.util.spec_from_file_location("pinned_q_generator", GENERATOR)
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    packet = json.loads(PACKET.read_bytes())
    output = HERE / "E128Session82f0/QPrototype"
    report = generator.generate_prototype(packet, output, leaf_index=3)
    assert report["squares"] == report["nonzero_squares"] == 4
    assert len(report["actual_branch_hypotheses"]) == 7
    assert report["halves"] == 7 and report["facet_products"] == 79
    assert report["new_linear_square_assumptions"] == 0
    reused = []
    for relative, expected in [
        ("compression/q3_8-vector-verifier.json",
         "7d02928104075faf2df4e0bdd8a326b2ffc3dba96364c475224991c83199b5ad"),
        ("compression/q3_8-matrix-verifier.json",
         "5fd78023d1003ebb877b477e035bc737d5bef9c7f8bc05f25d095d04fc99c822"),
    ]:
        path = ROOT / relative
        assert digest(path) == expected
        review = json.loads(path.read_bytes())
        assert review.get("certificate_sha256", review.get("sha256")) == PACKET_SHA
        reused.append({"path": relative, "sha256": expected})
    report.update(
        certificate_path="compression/alpha-3-8-sos-common-grid.json",
        certificate_sha256=PACKET_SHA,
        generator_sha256=GENERATOR_SHA,
        reproduction_script_sha256=digest(Path(__file__)),
        source_pin="cab699ae1168696a0bef6ff3be234429737df6b2",
        selected_leaf_exact_decomposition_checked=True,
        full_packet_replay_executed_this_generation=False,
        reused_full_packet_reviews=reused,
        lean_compile_executed=False,
        lean_kernel_verdict=False,
        registered_stock_verdict=None,
    )
    for item in report["modules"]:
        raw = (output / item["filename"]).read_bytes()
        item["git_blob"] = hashlib.sha1(
            b"blob " + str(len(raw)).encode() + b"\0" + raw
        ).hexdigest()
        item["path"] = str((output / item["filename"]).relative_to(ROOT))
    (HERE / "generation-receipt.json").write_bytes(
        (json.dumps(report, indent=2) + "\n").encode()
    )
    # Independent contract authors can check these explicit rows against the
    # original input graph and the packet. No extra ordering or square facet is
    # introduced: all signed square normals are unconditional square terms.
    contract = {
        "scope": "One conditional q leaf, not the full donor domain",
        "leaf_index": 3,
        "graph_mask": 24574,
        "source_labels": generator.B.LABELS,
        "heavy_source_labels": sorted(generator.B.HEAVY),
        "coordinate_undirected_edges": generator.B.EDGES,
        "maximal_independent_masks": generator.B.MASKS,
        "alpha": "3/8",
        "weight_type": "Fin 13 -> Real",
        "nonnegative_weights": True,
        "mass": "sum of all 13 weights",
        "independent_mass_bound": "Every listed independent mask has mass <= 3/8 * mass",
        "heavy_mass_bound": "Heavy mass >= mass/2",
        "actual_branch_rows_a_dot_w_ge_b_mass": report["actual_branch_hypotheses"],
        "conclusion": "Exists nonnegative t <= w, mass t = mass w/2, and ordered energy t <= (mass w)^2/25",
        "new_square_assumptions": 0,
        "certificate_sha256": PACKET_SHA,
        "candidate_theorem": "E128Session82f0.QPrototype.cell",
        "independent_type_gate_status": "NOT_YET_COMPILED",
    }
    (HERE / "contract-input.json").write_bytes(
        (json.dumps(contract, indent=2) + "\n").encode()
    )
    print(json.dumps({"modules": report["modules"],
                      "receipt_sha256": digest(HERE / "generation-receipt.json"),
                      "contract_sha256": digest(HERE / "contract-input.json"),
                      "status": report["status"]}, indent=2))


if __name__ == "__main__":
    main()
