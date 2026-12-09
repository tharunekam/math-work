"""Build-only controls for exact tile enumeration and all newly added CP-SAT rows."""
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path

import q_closed_tile_search as search
from cap_replay_review import Q, slot_sets

HERE = Path(__file__).resolve().parent
QUARTET = HERE / "tile-quartet-S47.json"
CONTROL = HERE / "q-closed-results/C90-original-s0-z10-S47-build"


def independent_catalog(arcs, component):
    lo = min(v for e in arcs for v in e)
    hi = max(v for e in arcs for v in e)
    possible = set(arcs)
    tiles = {}
    for p in range(lo,hi+1):
        # Six is the smallest maximum absolute half-span; unavailable larger spans are filtered below.
        for k in range(1,min(p-lo,hi-p)//6+1):
            for orient in (-1,1):
                for family, offsets in [("triple",(2,-3,-6)), ("short4",(1,-2,-3,-6)),
                                      ("long4",(-6,7,14,-21))]:
                    E = tuple((p-orient*k*d,p+orient*k*d) for d in offsets)
                    if not set(E) <= possible:
                        continue
                    assert len({a for a,b in E}) == len({b for a,b in E}) == len(E)
                    edges = {component[a]:component[b] for a,b in E}
                    assert len(edges)==len(set(edges.values()))==len(E)
                    # Direct per-start visited sets independently detect cycles.
                    good = True
                    for start in edges:
                        current = start
                        visited = set()
                        while current in edges:
                            if current in visited:
                                good = False
                                break
                            visited.add(current)
                            current = edges[current]
                    if good:
                        assert {a+b for a,b in E} == {2*p}
                        assert sum((Fraction(1,b-a) for a,b in E), Fraction()) == 0
                        tiles[(p,orient*k,family)] = E
    return tiles


def check_extension():
    # The capped finite graph at width C+8 and spin m equals the width C
    # graph at spin m+1. The old final Q translate is simply reclassified.
    widths = range(26,213)
    for C in widths:
        packet = {(C-a,C-b) for a,b in Q}
        end_slots = slot_sets(C+8)
        start_slots = slot_sets(C)
        assert end_slots[0] - start_slots[0] == {a for a,b in packet}
        assert end_slots[1] - start_slots[1] == {b for a,b in packet}
        assert all(old <= new for old,new in zip(start_slots,end_slots))
        assert len({a for a,b in packet}) == len({b for a,b in packet}) == 8
        short = {(C-6-d,C-6+d) for d in (1,-2,-3,-6)}
        long = {(C-4+d,C-4-d) for d in (-6,7,14,-21)}
        assert not short & long and packet == short | long
        for tile in (short,long):
            assert sum(Fraction(1,b-a) for a,b in tile) == 0
        for t in range(22,30):
            for m in range(2,8):
                n=t+(C+8)+8*m
                assert n == t+C+8*(m+1)
                assert {(n-a,n-b) for a,b in packet} == {(t+8*(m+1)+a,t+8*(m+1)+b) for a,b in Q}
    def lift(U):
        return tuple(j if j<3 else 3+(j-3+1)%3 for j in (U[i] for i in (0,1,3,2,5,4)))
    def rotated(U,m):
        sources=(0,1,2+(0-m)%2,2+(1-m)%2,4+(0-m)%2,4+(1-m)%2)
        return tuple(j if j<3 else 3+(j-3+m)%3 for j in (U[i] for i in sources))
    maps = set(map(tuple,json.loads((search.ROOT/"allowed-upper/allowed_maps.json").read_bytes())))
    assert len(maps) == 30 and set(map(lift,maps)) == maps
    assert all(rotated(lift(U),m) == rotated(U,m+1) for U in maps for m in range(2,8))
    return dict(width_pairs=len(widths),source_widths=[26,212],target_widths=[34,220],
                spin_and_phase_identities_checked=len(widths)*48,
                all_30_archived_maps_closed_under_port_rotation=True,
                short4={"p":"C-6","signed_scale":1}, long4={"p":"C-4","signed_scale":-1},
                old_and_new_quartet_identical=True, existing_cap_assumed=True,
                discovered_actual_upper_cap=False)


def check():
    cp,_ = search.hybrid.load_engine()
    base,arcs,variables,_,_ = search.hybrid.build(90,0,10,None,cp)
    components,*_ = search.hybrid.frozen.free_chains(90,0,10,None)
    nvars,nrows = len(base.proto.variables),len(base.proto.constraints)
    base_hash = search.pinned.proto_digest(base,HERE)
    assert base_hash == "0d5abf18ec6aec28588344b5f22add94259e3fbc381eb963965ea7507df1a1bb"
    quartet = list(map(tuple,json.loads(QUARTET.read_bytes())))
    assert [b-a for a,b in quartet] == [3,-5,-9,-45]
    assert {a+b for a,b in quartet} == {47} and sum(Fraction(1,b-a) for a,b in quartet) == 0
    expected = independent_catalog(arcs, components)
    model = base.clone()
    variables = [model.get_bool_var_from_proto_index(x.index) for x in variables]
    tiles,selectors,stats = search.add_tile_cover(model,arcs,variables,quartet,components,90)
    got = {(p,k,n):es for p,k,n,es in tiles}
    assert got == expected and len(got) == len(tiles)
    assert expected[21,1,"triple"] == ((19,23),(24,18),(27,15))
    short_keys = {(p,k) for p,k,fam in expected if fam == "short4"}
    long_keys = {(p,k) for p,k,fam in expected if fam == "long4"}
    same_center_scale = short_keys & long_keys
    assert same_center_scale
    assert len({model.proto.variables[v.index].name for v in selectors}) == len(selectors)
    for e in quartet:
        assert all(e not in E for E in expected.values())
    incidence = defaultdict(set)
    for (p,k,n,E),selector in zip(tiles,selectors,strict=True):
        assert selector.index >= nvars
        v = model.proto.variables[selector.index]
        assert v.name == f"tile_{n}_{p}_{k}" and list(v.domain)==[0,1]
        for edge in expected[p,k,n]:
            incidence[edge].add(selector.index)
    assert len(model.proto.variables) == nvars+len(expected)
    assert len(model.proto.constraints) == nrows+len(arcs)
    for i,(edge,x) in enumerate(zip(arcs,variables,strict=True)):
        constraint = model.proto.constraints[nrows+i]
        assert constraint.has_linear() and not list(constraint.enforcement_literal)
        row = constraint.linear
        fixed = edge in quartet
        assert list(row.domain) == ([1,1] if fixed else [0,0])
        terms = dict(zip(row.vars,row.coeffs,strict=True))
        assert terms == {x.index:1, **{s:-1 for s in incidence[edge]}}
        assert len(terms) == len(row.vars)
    stripped = model.clone()
    stripped.proto.constraints.clear()
    stripped.proto.variables.clear()
    for i in range(nvars):
        stripped.proto.variables.add().copy_from(model.proto.variables[i])
    for i in range(nrows):
        stripped.proto.constraints.add().copy_from(model.proto.constraints[i])
    assert search.pinned.proto_digest(stripped,HERE) == base_hash
    assert not model.validate()
    model_hash = search.pinned.proto_digest(model,HERE)
    model_path = CONTROL.with_suffix(".model.json")
    receipt_path = CONTROL.with_suffix(".receipt.json")
    header,receipt = (json.loads(p.read_bytes()) for p in (model_path,receipt_path))
    assert all(receipt[k] == v for k,v in header.items())
    assert receipt["source_sha256"] == search.digest(search.__file__)
    assert receipt["dependencies_sha256"] == search.INPUT_PINS
    assert receipt["restrictions"]["required_edges_file_sha256"] == search.digest(QUARTET)
    assert receipt["restrictions"]["required_edges"] == list(map(list,quartet))
    assert receipt["model_proto_sha256"] == model_hash and receipt["status"]=="BUILT"
    assert receipt["build_only"] and "solver_seconds" not in receipt
    assert all(receipt[k] is False for k in ("solver_incumbent","exact_upper_verified","cap_full_replay",
                                             "formal_exclusion","full_problem_solved"))
    corrupt = [(22,25),(26,21),(28,19),(45,2)]
    try:
        search.validate_row(corrupt,47)
    except ValueError:
        pass
    else:
        raise AssertionError("nonneutral quartet accepted")
    assert not search.compatible_with_chains([(0,1),(1,0)],{0:0,1:1})
    assert search.compatible_with_chains([(0,1),(1,2)],{0:0,1:1,2:2})
    expected_covered = set().union(*map(set,expected.values())) | set(quartet)
    return dict(status="pass", physical_cap_solves=0, scope=receipt["scope"], q_extension=check_extension(),
                source_sha256=search.digest(search.__file__),control_source_sha256=search.digest(__file__),
                quartet_file_sha256=search.digest(QUARTET),fixed_quartet_doubled_midpoint=47,
                quartet_exact_charge="0", fixed_arcs=quartet, integer_tile_counts=stats["tile_counts_by_family"],
                distinct_four_tile_families_at_shared_center_and_scale=len(same_center_scale),
                integer_tiles_independently_enumerated_by_midpoint_and_scale=len(expected),
                all_individual_rational_charges_zero=True, arc_cover_rows_independently_compared=len(arcs),
                variables=len(model.proto.variables),constraints=len(model.proto.constraints),
                frozen_hybrid_bytes_restored_after_removing_only_tiles_and_cover_rows=True,
                residual_tails_without_any_tile_or_quartet=sorted({a for a,b in arcs}-{a for a,b in expected_covered}),
                residual_heads_without_any_tile_or_quartet=sorted({b for a,b in arcs}-{b for a,b in expected_covered}),
                tile_catalog_sha256=stats["tile_catalog_sha256"],model_proto_sha256=model_hash,
                base_model_proto_sha256=base_hash, model_file_sha256=search.digest(model_path),
                build_only_receipt_sha256=search.digest(receipt_path))


if __name__ == "__main__":
    report = check()
    search.write_json(HERE/"q-closed-controls.json",report)
    print(json.dumps(report,sort_keys=True))
