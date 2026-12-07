"""Compare the native geometry checker to exhaustive cell covers on small boards."""
from itertools import combinations_with_replacement
from functools import lru_cache
def cell_reference(side, shapes):
    positions = [[] for _ in shapes]
    for i, (a, b) in enumerate(shapes):
        for w, h in {(a, b), (b, a)}:
            for y in range(side-h+1):
                for x in range(side-w+1):
                    bits = sum(1 << (xx+side*yy) for yy in range(y,y+h) for xx in range(x,x+w))
                    positions[i].append(bits)
    full = (1 << (side*side)) - 1
    @lru_cache(None)
    def visit(occupied, available):
        if occupied == full:
            return available == 0
        first = (full^occupied) & -(full^occupied)
        for i, options in enumerate(positions):
            if not available & (1<<i): continue
            for mask in options:
                if first & mask and not mask & occupied:
                    if visit(occupied | mask, available ^ (1<<i)): return True
        return False
    return visit(0, (1 << len(shapes))-1)
def compare(solver, solve_boards):
    boards, expected = [], []
    for side in (2,3,4):
        shapes = [(a,b) for a in range(1,side+1) for b in range(a,side+1)]
        for count in range(1,7):
            for inventory in combinations_with_replacement(shapes,count):
                if sum(a*b for a,b in inventory)!=side*side:continue
                expected.append(int(cell_reference(side,inventory)))
                boards.append((side,[(a,b,k) for k,(a,b) in enumerate(inventory)]))
    actual = solve_boards(solver,boards,1000000)
    assert [actual[i][0] for i in range(len(boards))] == expected
    return {'inventories':len(boards),'tileable':sum(expected),'impossible':len(boards)-sum(expected),'max_visits':max(a[1] for a in actual.values())}

if __name__ == "__main__":
    import json
    import sys
    from survey import solve_boards
    print(json.dumps(compare(sys.argv[1], solve_boards)))
