"""Build-only comparison of C90 restriction rows against the frozen hybrid model."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import restricted_cap_search as search

HERE = Path(__file__).resolve().parent
SEED = HERE / "restricted-seed-seven.json"
CONTROL = HERE / "restricted-results/C90-original-s0-z10-seven-no-reverse-build"
EXPECTED_BASE = "0d5abf18ec6aec28588344b5f22add94259e3fbc381eb963965ea7507df1a1bb"


def check():
    metadata = {}
    required = search.read_required_edges(SEED, metadata)
    reductions = search.ROOT / "triage-upper/physical-reductions.json"
    example, = [e for e in json.loads(reductions.read_bytes())["original_core_direct_examples"]
                if (e["C"], e["shift"], e["sink"]) == (90, 0, 10)]
    seed = example["seed_only"]
    source_edges = seed["quartet"] + seed["integer_midpoint_primitive_rows"][0][1]
    assert required == list(map(tuple, source_edges)) and len(required) == 7
    groups = {}
    for a, b in required:
        groups[a+b] = groups.get(a+b, Fraction()) + Fraction(1, b-a)
    assert groups == {47: 0, 42: 0}

    cp, _ = search.hybrid.load_engine()
    base, arcs, variables, _, _ = search.hybrid.build(90, 0, 10, None, cp)
    before = len(base.proto.constraints)
    assert search.proto_digest(base, HERE) == EXPECTED_BASE
    assert all(base.proto.variables[var.index].name == f"hh_{a}_{b}"
               for (a, b), var in zip(arcs, variables, strict=True))
    variants = []
    for prohibit, forced in [(False, []), (True, []), (False, required), (True, required)]:
        model = base.clone()
        selected = [model.get_bool_var_from_proto_index(var.index) for var in variables]
        search.apply_restrictions(model, 90, arcs, selected, forced, prohibit)
        expected_units = {f"hh_{a}_{b}": 0 for a,b in arcs if prohibit and a % 2 == 1 and b % 2 == 0}
        expected_units.update({f"hh_{a}_{b}": 1 for a,b in forced})
        actual_units = {}
        for i in range(before, len(model.proto.constraints)):
            row = model.proto.constraints[i]
            assert row.has_linear() and not list(row.enforcement_literal)
            lin = row.linear
            var, = list(lin.vars)
            assert list(lin.coeffs) == [1]
            val, upper = list(lin.domain)
            assert val == upper and val in (0, 1)
            name = model.proto.variables[var].name
            assert name not in actual_units
            actual_units[name] = val
        assert actual_units == expected_units and not model.validate()
        restricted_hash = search.proto_digest(model, HERE)
        stripped = model.clone()
        stripped.proto.constraints.clear()
        for i in range(before):
            stripped.proto.constraints.add().copy_from(model.proto.constraints[i])
        assert search.proto_digest(stripped, HERE) == EXPECTED_BASE
        variants.append(dict(no_reverse_crossings=prohibit, required_edges=len(forced),
                             zero_fixings=sum(v==0 for v in actual_units.values()),
                             one_fixings=sum(actual_units.values()), constraints=len(model.proto.constraints),
                             variables=len(model.proto.variables), model_proto_sha256=restricted_hash,
                             original_model_byte_identical_after_removing_added_rows=True))
    model_path = CONTROL.with_suffix(".model.json")
    receipt_path = CONTROL.with_suffix(".receipt.json")
    model_info = json.loads(model_path.read_bytes())
    receipt = json.loads(receipt_path.read_bytes())
    assert all(receipt[k] == v for k,v in model_info.items())
    assert receipt["source_sha256"] == search.digest(search.__file__)
    assert receipt["restrictions"]["no_reverse_crossings"] is True
    assert receipt["restrictions"]["required_edges"] == source_edges
    assert receipt["restrictions"]["required_edges_file_sha256"] == search.digest(SEED)
    assert receipt["model_proto_sha256"] == variants[-1]["model_proto_sha256"]
    assert receipt["hybrid_model_proto_sha256"] == EXPECTED_BASE
    assert receipt["status"] == "BUILT" and receipt["build_only"] and "solver_seconds" not in receipt
    assert all(receipt[k] is False for k in ("solver_incumbent", "exact_upper_verified", "cap_full_replay",
                                             "formal_exclusion", "full_problem_solved"))
    rejected = []
    with TemporaryDirectory() as directory:
        for name, raw in [("bool", "[[true,2]]"), ("duplicate", "[[1,2],[1,2]]"),
                          ("self_loop", "[[1,1]]"), ("negative", "[[-1,2]]"), ("wrong_shape","[1,2]")]:
            path = Path(directory) / name
            path.write_text(raw)
            info = {}
            try:
                search.read_required_edges(path, info)
            except ValueError:
                assert info["required_edges_file_sha256"] == hashlib.sha256(raw.encode()).hexdigest()
                rejected.append(name)
            else:
                raise AssertionError(name)
    for name, edges in [("unavailable", [(10000, 10002)]),
                        ("conflicting_reverse", [next((a,b) for a,b in arcs if a%2==1 and b%2==0)])]:
        try:
            search.apply_restrictions(base, 90, arcs, variables, edges, True)
        except ValueError:
            rejected.append(name)
        else:
            raise AssertionError(name)
    assert search.proto_digest(base, HERE) == EXPECTED_BASE
    return dict(status="pass", scope="C90 original core, shift 0, sink 10; candidate experiment only",
                physical_cap_solves=0, source_sha256=search.digest(search.__file__),
                control_source_sha256=search.digest(__file__), reductions_sha256=search.digest(reductions),
                seed_sha256=search.digest(SEED), seed_pole_sums={p:str(s) for p,s in groups.items()},
                frozen_hybrid_sha256=search.PINS["cap-search/hybrid_any_search.py"],
                hybrid_model_proto_sha256=EXPECTED_BASE, variants=variants, input_rejection_controls=rejected,
                model_file_sha256=search.digest(model_path), build_only_receipt_sha256=search.digest(receipt_path))


if __name__ == "__main__":
    report = check()
    search.write_json(HERE / "restricted-controls.json", report)
    print(json.dumps(report, sort_keys=True))
