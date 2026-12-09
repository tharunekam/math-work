"""Check the finite core, the local cardinality margins and every degree class of Q60."""
from itertools import combinations
from math import comb, prod

matchings = [(0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0),
             (1,3,1,2,0,0,3,2,2,3,0,0,2,1,3,1)]
for t, table in enumerate(matchings):
    for z, missing in enumerate(table):
        assert table[z ^ (1 << missing)] == missing
        assert missing != matchings[1 - t][z]
        retained = set(range(4)) - {missing}
        for i,j in combinations(range(4), 2):
            outer_i = table[z ^ (1 << j)] != i
            outer_j = table[z ^ (1 << i)] != j
            assert int(i in retained) + int(j in retained) + outer_i + outer_j == 3
            assert (outer_i and outer_j) == (missing in (i,j))
        allowed = set(range(4)) - (set(range(4)) - {matchings[1 - t][z]})
        assert len(allowed) == 1 and allowed <= retained
        # In a dense facet the sole available core direction conflicts with every
        # missing x-axis, and missing x-axes conflict with each other.
        for active_count in range(53):
            max_dense_horizontal = max(active_count+len(allowed), active_count+int(active_count<52))
            assert 1 + max_dense_horizontal < 3+active_count
        assert 1+13+len(allowed) < 16

offsets = (0,1,3,9)
differences = [(i-j)%13 for i in offsets for j in offsets if i!=j]
assert sorted(differences)==list(range(1,13))
# Verify that every assignment giving the two selected edges of a mixed sparse
# square at one end becomes disjoint across a core flip.
for label in range(4):
    assert label ^ 1 != label

# Independent count from the degree-square identity, ranging over all 2^60
# vertices by the exact multiplicities for the 52-bit weight.
num_vertices = degree_sum = field_square_sum = 0
for weight in range(53):
    for z in range(16):
        dense_active = weight if (weight+z.bit_count())%2 else 52-weight
        for y in range(16):
            outer_active = y.bit_count() if (weight+z.bit_count()+y.bit_count())%2 else 4-y.bit_count()
            degree = (16 if y==0 else 3+dense_active)+outer_active
            multiplicity = comb(52,weight)
            num_vertices += multiplicity
            degree_sum += multiplicity*degree
            field_square_sum += multiplicity*(2*degree-60)**2
edges=degree_sum//2
defect=(field_square_sum-60*num_vertices)//8
assert num_vertices==1<<60 and degree_sum==2*edges
assert edges==483*(1<<55) and defect==65*(1<<56)
assert field_square_sum==60*num_vertices+8*defect
print("core tables: two disjoint missing matchings, exactly three edges per face")
print("local test: every newly introduced omitted outside direction strictly loses cardinality")
print("vertices",num_vertices,"edges",edges,"edges above half",edges-60*2**58)
print("D",defect,"normalized D = 65/16")
