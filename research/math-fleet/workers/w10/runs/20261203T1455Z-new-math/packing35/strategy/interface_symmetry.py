"""D4 transport of semantic C3333X3 interface clauses; no solver imports.

    transport = SymmetryTransport(model)
    for image in transport.orbit(clause):
        solver.add_clause(image["clause"])
        # Persist image["transform_ids"] together with the original proof/core.

Only tile, exact corner-pattern, and cross-hole variables are mapped. Covered
cell variables, counters, adders, and private oracle variables are rejected.
The full packing problem has these symmetries; no syntactic automorphism of
the auxiliary-variable CNF is asserted. Transport preserves a clause's existing
full-extension justification. It does not certify the original clause/core.
"""

from __future__ import annotations

from hashlib import sha256
from itertools import product
from types import MappingProxyType


TRANSFORM_IDS = (
    "identity", "rot90", "rot180", "rot270",
    "reflect_rows", "reflect_columns", "transpose", "anti_transpose",
)
BOARD_SIDE = 35
MAX_COORDINATE = BOARD_SIDE - 1
BOARD = frozenset(product(range(BOARD_SIDE), repeat=2))
ORDERED_BOARD = tuple(sorted(BOARD))
CROSS = frozenset(p for p in BOARD if 17 in p)
QUADRANTS = tuple(
    frozenset((r, c) for r, c in BOARD if r != 17 and c != 17
              and (r > 17) == (q >= 2) and (c > 17) == bool(q % 2))
    for q in range(4)
)


class UnmappedVariableError(ValueError):
    """A clause contains a variable without a declared geometric meaning."""


def _point_image(point, transform_id):
    r, c = point
    n = MAX_COORDINATE
    if transform_id == "identity":
        return r, c
    if transform_id == "rot90":
        return c, n - r
    if transform_id == "rot180":
        return n - r, n - c
    if transform_id == "rot270":
        return n - c, r
    if transform_id == "reflect_rows":
        return n - r, c
    if transform_id == "reflect_columns":
        return r, n - c
    if transform_id == "transpose":
        return c, r
    if transform_id == "anti_transpose":
        return n - c, n - r
    raise KeyError(f"Unknown D4 transform: {transform_id!r}")


def _tile_cells(tile):
    if len(tile) != 4:
        raise ValueError(f"Expected a canonical four-coordinate V tile: {tile!r}")
    r, c, a, b = tile
    if not (0 <= r <= 32 and 0 <= c <= 32 and a in (0, 2) and b in (0, 2)):
        raise ValueError(f"Illegal 35-board V placement: {tile!r}")
    return frozenset((r + i, c + j) for i, j in product(range(3), repeat=2)
                     if i == a or j == b)


def _positive_variable(variable):
    if type(variable) is not int or variable <= 0:
        raise ValueError(f"Expected a positive integer Boolean variable, got {variable!r}")
    return variable


class SymmetryTransport:
    """Verified eight-element permutation action on semantic interface IDs.

    Transform IDs are the strings in ``transform_ids``. ``rot90`` maps (r,c)
    to (c,34-r). Clause images are canonicalized by deleting repeated literals
    and sorting numerically. Every literal's sign is preserved. Empty clauses
    and tautological clauses are transported without changing their meaning.

    ``orbit(clause)`` returns a list of dictionaries:
      {"clause": list[int], "transform_ids": list[str]}.
    Each distinct image appears once; its transform_ids list contains every
    symmetry producing that same image. Input clauses and the model are never
    modified. Public maps are read-only.
    """

    transform_ids = TRANSFORM_IDS

    def __init__(self, model):
        points = {g: {p: _point_image(p, g) for p in ORDERED_BOARD}
                  for g in TRANSFORM_IDS}
        for g in TRANSFORM_IDS:
            if set(points[g].values()) != BOARD:
                raise ValueError(f"Point transform {g} is not a board bijection")
        self.point_maps = MappingProxyType({g: MappingProxyType(p) for g, p in points.items()})

        tiles = tuple(tuple(t) for t in model["tiles"])
        if len(tiles) != 756:
            raise ValueError("This transport requires the complete 756-placement cross interface")
        tile_footprints = {v: _tile_cells(t) for v, t in enumerate(tiles, 1)}
        footprint_to_tile = {p: v for v, p in tile_footprints.items()}
        expected_footprints = {_tile_cells(t) for t in product(range(33), range(33), (0, 2), (0, 2))
                               if _tile_cells(t) & CROSS}
        if len(footprint_to_tile) != 756 or set(footprint_to_tile) != expected_footprints:
            raise ValueError("The interface tile list is not exactly the legal full-footprint cross placements")

        if len(model["flags"]) != 4:
            raise ValueError("Expected exactly four quadrant pattern tables")
        pattern_meaning = {}
        pattern_to_flag = {}
        for q, rows in enumerate(model["flags"]):
            if len(rows) != 658:
                raise ValueError("C3333X3 transport requires all 658 three-hole patterns per quadrant")
            for row in rows:
                flag = _positive_variable(row["flag"])
                holes = frozenset(tuple(p) for p in row["holes"])
                if len(holes) != 3 or not holes <= QUADRANTS[q]:
                    raise ValueError(f"Invalid three-hole pattern for quadrant {q}: {row!r}")
                if flag in pattern_meaning or (q, holes) in pattern_to_flag:
                    raise ValueError("Duplicate corner flag or duplicate corner hole set")
                pattern_meaning[flag] = q, holes
                pattern_to_flag[q, holes] = flag

        cross_holes = {tuple(p): _positive_variable(v) for p, v in model["cross_holes"].items()}
        if set(cross_holes) != CROSS or len(set(cross_holes.values())) != 69:
            raise ValueError("Expected one distinct genuine-hole variable per central-cross cell")
        tile_ids = frozenset(tile_footprints)
        pattern_ids = frozenset(pattern_meaning)
        cross_ids = frozenset(cross_holes.values())
        if tile_ids & pattern_ids or tile_ids & cross_ids or pattern_ids & cross_ids:
            raise ValueError("Semantic variable classes must be pairwise disjoint")
        allowed = tile_ids | pattern_ids | cross_ids
        if max(allowed) > model["variables"]:
            raise ValueError("A semantic variable exceeds the model variable range")
        self.allowed_variables = allowed
        self.variable_kinds = MappingProxyType(
            {**{v: "interface_tile" for v in tile_ids},
             **{v: "corner_pattern" for v in pattern_ids},
             **{v: "cross_hole" for v in cross_ids}}
        )

        quadrant_by_cells = {cells: q for q, cells in enumerate(QUADRANTS)}
        quadrant_maps = {}
        maps = {}
        for g in TRANSFORM_IDS:
            pm = points[g]
            if frozenset(pm[p] for p in CROSS) != CROSS:
                raise ValueError(f"Transform {g} does not preserve the cross")
            qm = tuple(quadrant_by_cells[frozenset(pm[p] for p in quad)] for quad in QUADRANTS)
            quadrant_maps[g] = qm
            image = {}
            for variable, footprint in tile_footprints.items():
                image[variable] = footprint_to_tile[frozenset(pm[p] for p in footprint)]
            for flag, (q, holes) in pattern_meaning.items():
                target = qm[q], frozenset(pm[p] for p in holes)
                if target not in pattern_to_flag:
                    raise ValueError(f"Catalog is not closed under {g}: source flag {flag}")
                image[flag] = pattern_to_flag[target]
            for point, variable in cross_holes.items():
                image[variable] = cross_holes[pm[point]]
            if set(image) != allowed or set(image.values()) != allowed:
                raise ValueError(f"Semantic map for {g} is not a bijection")
            for category in (tile_ids, pattern_ids, cross_ids):
                if {image[v] for v in category} != category:
                    raise ValueError(f"Transform {g} mixes semantic variable classes")
            maps[g] = image
        self.variable_maps = MappingProxyType({g: MappingProxyType(v) for g, v in maps.items()})
        self.quadrant_maps = MappingProxyType(quadrant_maps)

        # Composition[outer][inner] means applying inner first, then outer.
        point_signature = {tuple(points[g][p] for p in ORDERED_BOARD): g for g in TRANSFORM_IDS}
        composition = {}
        for outer in TRANSFORM_IDS:
            composition[outer] = {}
            for inner in TRANSFORM_IDS:
                signature = tuple(points[outer][points[inner][p]] for p in ORDERED_BOARD)
                combined = point_signature[signature]
                composition[outer][inner] = combined
                if any(maps[outer][maps[inner][v]] != maps[combined][v] for v in allowed):
                    raise ValueError("Semantic variable maps do not obey the D4 composition law")
        if any(maps["identity"][v] != v for v in allowed):
            raise ValueError("Identity must fix every semantic variable")
        inverse = {}
        for g in TRANSFORM_IDS:
            matches = [h for h in TRANSFORM_IDS if composition[g][h] == composition[h][g] == "identity"]
            if len(matches) != 1:
                raise ValueError(f"Transform {g} has no unique inverse")
            inverse[g] = matches[0]
        self.composition = MappingProxyType({g: MappingProxyType(v) for g, v in composition.items()})
        self.inverse_transform_ids = MappingProxyType(inverse)

        digest = sha256()
        for g in TRANSFORM_IDS:
            digest.update((g + "\n").encode())
            for v in sorted(allowed):
                digest.update(f"{v} {maps[g][v]}\n".encode())
        self.map_sha256 = digest.hexdigest()

    def map_point(self, point, transform_id):
        """Map one board point; reject off-board coordinates and unknown IDs."""
        return self.point_maps[transform_id][tuple(point)]

    def map_variable(self, variable, transform_id):
        """Map a positive semantic variable; reject all unmapped auxiliaries."""
        _positive_variable(variable)
        if variable not in self.allowed_variables:
            raise UnmappedVariableError(
                f"Variable {variable} is not a tile, exact corner-pattern flag, or cross-hole variable; "
                "auxiliary/private variables cannot be transported by this API"
            )
        return self.variable_maps[transform_id][variable]

    def map_literal(self, literal, transform_id):
        """Map a positive or negative literal, preserving its sign exactly."""
        if type(literal) is not int or literal == 0:
            raise ValueError("Expected a nonzero integer literal; omit DIMACS trailing zero")
        target = self.map_variable(abs(literal), transform_id)
        return target if literal > 0 else -target

    def transform_clause(self, clause, transform_id):
        """Return one sorted, duplicate-free image without mutating the input."""
        # Validate the transform even for an empty clause.
        self.variable_maps[transform_id]
        return sorted({self.map_literal(lit, transform_id) for lit in clause})

    def orbit(self, clause):
        """Return distinct image records, merging all corresponding transform IDs."""
        original = tuple(clause)
        images = {}
        for g in TRANSFORM_IDS:
            transformed = tuple(self.transform_clause(original, g))
            if transformed not in images:
                images[transformed] = {"clause": list(transformed), "transform_ids": []}
            images[transformed]["transform_ids"].append(g)
        return list(images.values())

    def manifest(self):
        """Return compact, JSON-serializable construction-check metadata."""
        return {
            "schema": "a214294-interface-d4-transport-v1",
            "transform_ids": list(TRANSFORM_IDS),
            "board_points": 1225,
            "interface_tile_variables": 756,
            "corner_pattern_variables": 2632,
            "cross_hole_variables": 69,
            "semantic_variables": len(self.allowed_variables),
            "map_sha256": self.map_sha256,
            "quadrant_maps": {g: list(self.quadrant_maps[g]) for g in TRANSFORM_IDS},
            "inverse_transform_ids": dict(self.inverse_transform_ids),
            "composition_outer_after_inner": {g: dict(self.composition[g]) for g in TRANSFORM_IDS},
            "point_bijections_checked": 8,
            "semantic_bijections_checked": 8,
            "catalog_image_checks": 8 * 2632,
            "semantic_composition_checks": 64 * len(self.allowed_variables),
            "identity_checked": True,
            "complete_catalog_closed_under_D4": True,
            "signs_preserved": True,
            "unmapped_auxiliaries_rejected": True,
            "scope": "Transport of already-justified necessary clauses for full C3333X3 extensions; no mapping of auxiliary variables and no solver use.",
        }
