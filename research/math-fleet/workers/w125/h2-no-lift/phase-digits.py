"""Enumerate the two residual phase grids and their common absolute differences."""
def accepted_edges(size):
    rows = []
    for first in range(10):
        for second in range(10):
            differences = set()
            for index in range(size):
                digit, next_index = divmod(10 * index + first, size)
                next_digit = (10 * next_index + second) // size
                differences.add(abs(digit - next_digit))
            if len(differences) == 1:
                rows.append((first, second, differences.pop()))
    return rows


for size in (3, 9):
    edges = accepted_edges(size)
    seconds = sorted({edge[1] for edge in edges})
    assert seconds == list(range(0, 10, size))
    for index in range(size):
        for digit in seconds:
            assert (10 * index + digit) % size == index
    print(f"N={size}: {len(edges)} edges, possible second digits {seconds}")
