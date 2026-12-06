"""Verify the exact tile multiset and cell coverage independently of CP-SAT."""

def verify(tiles, sides, pieces, *, allow_partial=False, tile_kind="oblong"):
    if tile_kind not in ("oblong", "domino"):
        raise ValueError("Unknown tile kind")
    selected = [piece["k"] for piece in pieces]
    if allow_partial:
        if len(selected) != len(set(selected)) or not set(selected).issubset(tiles):
            raise ValueError("Incorrect partial tile multiset")
    elif sorted(selected) != sorted(tiles):
        raise ValueError("Incorrect tile multiset")
    boards = [[0] * side for side in sides]
    for piece in pieces:
        k, board, x, y, width, height = (
            piece[key] for key in ("k", "board", "x", "y", "width", "height")
        )
        if any(type(v) is not int for v in (k, board, x, y, width, height)):
            raise ValueError("Nonintegral placement")
        longer_side = 2 * k if tile_kind == "domino" else k + 1
        if sorted((width, height)) != [k, longer_side] or not 0 <= board < len(sides):
            raise ValueError(f"Invalid dimensions or board for {tile_kind} {k}")
        side = sides[board]
        if not (0 <= x <= side - width and 0 <= y <= side - height):
            raise ValueError(f"{tile_kind.capitalize()} {k} falls outside board {board}")
        mask = ((1 << width) - 1) << x
        for row in range(y, y + height):
            if boards[board][row] & mask:
                raise ValueError(f"{tile_kind.capitalize()} {k} overlaps another {tile_kind}")
            boards[board][row] |= mask
    if not allow_partial:
        for side, rows in zip(sides, boards):
            if any(row != (1 << side) - 1 for row in rows):
                raise ValueError(f"Board of side {side} has uncovered cells")
    return sum(row.bit_count() for rows in boards for row in rows)
