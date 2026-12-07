"""Verify the concrete binary-field Gram constructions in DETERMINISTIC.md."""
from collections import Counter
import json

# Binary polynomial encodings, including the leading term.
FIELD_POLYNOMIAL = {8: 0b1011, 16: 0b10011, 32: 0b100101}


def field_product(left, right, order):
    value = 0
    while right:
        if right & 1:
            value ^= left
        right >>= 1
        left <<= 1
        if left & order:
            left ^= FIELD_POLYNOMIAL[order]
    return value


def direction_sizes(order, defect):
    degree = order - defect
    if defect == 2:
        truncated = [4, order//2, order//2]
    else:
        assert defect >= 6 and defect % 4 == 2
        total = defect**2 // 4
        terms = [1 << bit for bit in range(total.bit_length()) if total >> bit & 1]
        while len(terms) < defect:
            largest = max(terms)
            assert largest >= 2
            terms.remove(largest)
            terms.extend([largest//2, largest//2])
        truncated = [4*value for value in terms]
    assert len(truncated) <= degree <= order
    sizes = truncated + [order]*(degree-len(truncated))
    assert all(4 <= size <= order and size & (size-1) == 0 for size in sizes)
    assert sum(sizes) == degree**2
    return sizes


def verify(order, defect):
    degree = order - defect
    vertices = order**2
    sizes = direction_sizes(order, defect)
    for multiplier in range(1, order):
        assert len({field_product(multiplier,x,order) for x in range(order)}) == order

    support = set()
    incidence_rows = [0]*vertices
    column_count = 0
    # Encode (x,y) by x+order*y. Low two bits of x give its projection onto W.
    side = {point for point in range(vertices) if point % 4 == 0}
    for slope,size in enumerate(sizes):
        subgroup = {x + order*field_product(slope,x,order) for x in range(size)}
        assert len(subgroup) == size and not (support & subgroup)
        support.update(subgroup-{0})

        covered = set()
        for point in range(vertices):
            if point in covered:
                continue
            coset = {point ^ step for step in subgroup}
            assert not (covered & coset)
            assert 4*len(side & coset) == size
            for member in coset:
                incidence_rows[member] |= 1 << column_count
            covered.update(coset)
            column_count += 1
        assert len(covered) == vertices

    leave_degree = vertices-1-degree*(degree-1)
    assert len(support) == degree*(degree-1)
    assert column_count == sum(vertices//size for size in sizes)
    assert all(row.bit_count() == degree for row in incidence_rows)
    cut = 0
    for left in range(vertices):
        count = 0
        for right in range(vertices):
            gram = (incidence_rows[left] & incidence_rows[right]).bit_count()
            adjacent = left != right and (left ^ right) not in support
            assert gram == (degree-1)*int(left == right)+1-int(adjacent)
            count += adjacent
            if left in side and right not in side:
                cut += adjacent
        assert count == leave_degree

    side_size = len(side)
    remainder = degree*side_size % vertices
    base = (vertices-degree**2)*side_size*(vertices-side_size)
    required = base + remainder*(vertices-remainder)
    assert vertices*cut == base
    assert remainder == vertices//2 and required - vertices*cut == vertices**2//4
    return {"q":order,"a":defect,"k":degree,"N":vertices,"leave_degree":leave_degree,
            "direction_sizes":sorted(Counter(sizes).items()),"gram_columns":column_count,
            "side_size":side_size,"cut":cut,"rounded_minimum":required//vertices}


if __name__ == "__main__":
    print(json.dumps([verify(q,a) for q,a in ((8,2),(16,6),(32,10))],indent=2))
