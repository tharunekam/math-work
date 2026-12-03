"""Independent geometric validation; does not import the CNF generator."""
from collections import Counter


def check_tiles(tiles, n=33, target=215):
    occupancies = Counter()
    for entry in tiles:
        if len(entry) != 4 or any(type(x) is not int for x in entry):
            raise ValueError('Each tile must give integer anchor and orientation')
        row, col, a, b = entry
        if not (0 <= row and row+3 <= n and 0 <= col and col+3 <= n
                and a in (0, 1) and b in (0, 1)):
            raise ValueError('Illegal official placement')
        horizontal = {(row+2*a, col+k) for k in (0, 1, 2)}
        vertical = {(row+k, col+2*b) for k in (0, 1, 2)}
        shape = horizontal | vertical
        assert len(shape) == 5
        occupancies.update(shape)
    if any(count != 1 for count in occupancies.values()):
        raise ValueError('Overlapping placements')
    board = {(r, c) for r in range(n) for c in range(n)}
    if not set(occupancies) <= board:
        raise ValueError('Placement extends outside board')
    holes = sorted(board - set(occupancies))
    if len(tiles) < target:
        raise ValueError('Too few tiles')
    assert len(occupancies) == 5*len(tiles)
    assert len(occupancies)+len(holes) == n*n
    return {'n': n, 'tile_count': len(tiles), 'covered_cells': len(occupancies),
            'hole_count': len(holes), 'holes': holes, 'pairwise_disjoint': True,
            'all_tiles_officially_legal': True, 'area_identity_checked': True}


def check_model(model, data):
    literals = set(model)
    if 0 in literals or any(-lit in literals for lit in literals):
        raise ValueError('Contradictory or zero model literal')
    if any(not any(lit in literals for lit in clause) for clause in data['clauses']):
        raise ValueError('Model does not satisfy generated CNF')
    placed = [tile for variable, tile in enumerate(data['tiles'], 1)
              if variable in literals]
    report = check_tiles(placed)
    asserted_holes = sorted(point for point, variable in data['holes'].items()
                            if variable in literals)
    if asserted_holes != report['holes']:
        raise ValueError('Hole variables disagree with independent geometry')
    if report['hole_count'] > 14:
        raise ValueError('Too many holes')
    normalized = placed[:215]
    normalized_report = check_tiles(normalized)
    assert normalized_report['tile_count'] == 215
    assert normalized_report['hole_count'] == 14
    return {'solver_model_geometry': report, 'tiles': placed,
            'normalized_215_tiles': normalized,
            'normalized_geometry': normalized_report,
            'all_cnf_clauses_checked': True}
