"""Exhaustively replay the diagonal stability equivalence on finite light cones."""

def move(bits, mask):
    return (bits ^ ((bits >> 1) | (bits >> 2))) & mask


def replay(radius):
    width = 2 * radius + 1
    mask = (1 << width) - 1
    windows = 0
    for initial in range(1 << width):
        row = initial
        flat = True
        for updates in range(radius + 1):
            flat = flat and (row & 1) == (initial & 1)
            neighbors = (initial >> 1) & ((1 << (2 * updates)) - 1)
            assert flat == (neighbors == 0), (initial, updates)
            windows += 1
            row = move(row, mask)
    return windows


def check_singleton(max_age):
    from check_common_horizon import physical_rows, white_parity

    horizon = 2 * max_age + 2
    rows = physical_rows(horizon)

    def cell(t, x):
        return rows[t] >> (horizon + x) & 1

    for age in range(1, max_age + 1):
        center = cell(age, 0)
        gap = next(x for x in range(1, age + 1) if cell(age, x))
        first_change = (gap + 1) // 2
        assert all(cell(age + s, s) == center for s in range(first_change))
        assert cell(age + first_change, first_change) != center
        bound = (age + 1) // 2 + 1
        stop = next(s for s in range(1, bound + 1) if not cell(age + s, s))
        lower = white_parity(rows, horizon, age - 2, age, stop)
        upper = white_parity(rows, horizon, age, age + 1, stop)
        assert lower ^ upper == center

    return max_age


if __name__ == "__main__":
    count = replay(7)
    print(f"{count} window lengths across every 15-bit initial row passed")
    ages = check_singleton(1000)
    print(f"Exact first change and sharp white-endpoint parity passed at {ages} singleton ages")
