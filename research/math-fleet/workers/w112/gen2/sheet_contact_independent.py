"""Test one-way foreign tree-row contacts on actual simplicial signed sheets."""
import json
from spare_sheet_construction import add_cycle, boundary, inc
from onepoint_replay import determinant


def choose_tree(cells, ground, apex, require=None, omit=None):
    table = inc(cells)
    root = list(range(len(cells)))
    def find(i):
        while i != root[i]:
            root[i] = root[root[i]]
            i = root[i]
        return i
    edges = [(r, hits) for r, hits in table.items()
             if apex not in r and max(r) >= ground and len(hits) == 2 and r != omit]
    edges.sort(key=lambda v: (v[0] != require, v[0]))
    result = []
    for row, ((i, _), (j, _)) in edges:
        a, b = find(i), find(j)
        if a != b:
            root[b] = a
            result.append(row)
    if len(result) != len(cells)-1 or (require is not None and require not in result):
        return None
    return result


def nonbridge(cells, ground, apex):
    for r, hits in sorted(inc(cells).items()):
        if min(r) >= ground and len(hits) == 2 and choose_tree(cells, ground, apex, omit=r) is not None:
            return r
    raise ValueError("no private nonbridge")


def check(n):
    ground = 2*(n+1)+1
    apex = ground-1
    top = [tuple(range(n+1)), tuple(range(n+1,2*(n+1)))]
    next_label = ground
    sheets = []
    old_rows = []
    for simplex in top:
        choices = [r for r, _ in boundary(simplex)]
        u, v = choices[0], choices[2]
        old_rows.append([u,v])
        words = [(tuple(sorted((*u,apex))), 1)]*2 + [(tuple(sorted((*v,apex))), 1)]
        cells, _, next_label = add_cycle(n,ground,words,next_label)
        sheets.append(cells)
    first_r, second_r = (nonbridge(cells,ground,apex) for cells in sheets)
    renaming = dict(zip(second_r, first_r))
    sheets[1] = [tuple(sorted(renaming.get(v,v) for v in f)) for f in sheets[1]]
    first = choose_tree(sheets[0],ground,apex,require=first_r)
    second = choose_tree(sheets[1],ground,apex,omit=first_r)
    assert first is not None and second is not None
    tables = [inc(cells) for cells in sheets]
    forward = [r for r in first if r in tables[1]]
    backward = [r for r in second if r in tables[0]]
    assert forward == [first_r] and len(tables[1][first_r]) == 2 and not backward
    pivots = first+second+old_rows[0]+old_rows[1]
    cells = sheets[0]+sheets[1]+top
    assert len(set(pivots)) == len(pivots) == len(cells) == len(set(cells))
    table = inc(cells)
    square = [[dict(table[r]).get(j,0) for j in range(len(cells))] for r in pivots]
    det = determinant(square)
    assert abs(det) == 1
    vertices = set().union(*map(set, cells), {apex})
    return {"dimension":n,"vertices":len(vertices),"square_order":len(cells),
            "forward_contacts":len(forward),"backward_contacts":len(backward),
            "other_sheet_cofaces":len(tables[1][first_r]),"determinant":det}


if __name__ == "__main__":
    print(json.dumps([check(n) for n in (2,3,4)],indent=2))
