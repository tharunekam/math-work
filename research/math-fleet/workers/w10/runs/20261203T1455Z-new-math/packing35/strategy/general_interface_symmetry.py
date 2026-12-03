"""D4 transport for all-budget physical tile/hole/pattern/count literals.

Reuse the independently audited three-hole transport, then extend it by exact
cell and quadrant meanings. This transports necessary physical clauses, not
auxiliary adder variables or a syntactic symmetry of the normalized master.
"""
from hashlib import sha256
from types import MappingProxyType

from interface_symmetry import SymmetryTransport


class GeneralSymmetry(SymmetryTransport):
    def __init__(self, model):
        view = dict(model)
        view["flags"] = [[r for r in rows if len(r["holes"]) == 3] for rows in model["flags"]]
        super().__init__(view)
        maps = {g: dict(v) for g, v in self.variable_maps.items()}
        kinds = dict(self.variable_kinds)
        pattern_to_flag = {(q, frozenset(map(tuple, row["holes"]))): row["flag"]
                           for q, rows in enumerate(model["flags"]) for row in rows}
        for g in self.transform_ids:
            pm, qm, vm = self.point_maps[g], self.quadrant_maps[g], maps[g]
            for p, variable in model["holes"].items():
                target = model["holes"][pm[p]]
                assert variable not in vm or vm[variable] == target
                vm[variable] = target
                kinds[variable] = "board_hole"
            for q, rows in enumerate(model["flags"]):
                for row in rows:
                    variable = row["flag"]
                    image = qm[q], frozenset(pm[tuple(p)] for p in row["holes"])
                    target = pattern_to_flag[image]
                    assert variable not in vm or vm[variable] == target
                    vm[variable] = target
                    kinds[variable] = "exact_corner_pattern"
            for q, bits in enumerate(model["quadrant_count_bits"]):
                for k, variable in enumerate(bits):
                    target = model["quadrant_count_bits"][qm[q]][k]
                    assert variable not in vm or vm[variable] == target
                    vm[variable] = target
                    kinds[variable] = "quadrant_hole_threshold"
        allowed = frozenset(kinds)
        assert all(set(v) == allowed == set(v.values()) for v in maps.values())
        assert all(maps["identity"][v] == v for v in allowed)
        for a in self.transform_ids:
            for b in self.transform_ids:
                c = self.composition[a][b]
                assert all(maps[a][maps[b][v]] == maps[c][v] for v in allowed)
        self.variable_maps = MappingProxyType({g: MappingProxyType(v) for g, v in maps.items()})
        self.variable_kinds = MappingProxyType(kinds)
        self.allowed_variables = allowed
        digest = sha256()
        for g in self.transform_ids:
            digest.update((g + "\n").encode())
            for v in sorted(allowed):
                digest.update(f"{v} {maps[g][v]}\n".encode())
        self.map_sha256 = digest.hexdigest()

    def manifest(self):
        return dict(schema="a214294-general-interface-d4-v1", semantic_variables=len(self.allowed_variables),
                    variable_kinds={k: sum(v == k for v in self.variable_kinds.values())
                                    for k in sorted(set(self.variable_kinds.values()))},
                    map_sha256=self.map_sha256,
                    quadrant_maps={g: list(v) for g, v in self.quadrant_maps.items()},
                    semantic_bijections_checked=8,
                    semantic_composition_checks=64 * len(self.allowed_variables),
                    scope="D4 images of necessary full-packing clauses. Exact2/3-hole flags and quadrant thresholds are transported by their physical meanings. Other auxiliaries are rejected.")
