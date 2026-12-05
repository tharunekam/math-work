"""Check the 21-step, 241-site strip using only its rightmost two words."""
import json
P = 21
M = (1 << P) - 1
a, b = 98307, 1717392
cols = [b, a]
while len(cols) < 242:
    a, b = ((a >> 1) | ((a & 1) << (P-1))) ^ (a | b), a
    cols.append(a)
cols.reverse()
copies = 1 + (1 << 7) + (1 << 14)
assert cols[:4] == [v*copies for v in [110,35,61,85]]
for i in range(1,len(cols)-1):
    for t in range(P):
        bit = lambda j,q: (cols[j] >> (q%P)) & 1
        assert bit(i,t+1) == (bit(i-1,t) ^ (bit(i,t)|bit(i+1,t)))
left = ((cols[0] >> 1) | ((cols[0]&1) << (P-1))) ^ (cols[0] | cols[1])
for t in range(P):
    assert (cols[0] >> ((t+1)%P))&1 == (((left>>t)&1)^(((cols[0]>>t)&1)|((cols[1]>>t)&1)))
print(json.dumps(dict(temporal_period=P,interior_only_columns=len(cols),
    fully_updated_columns_with_free_exterior=len(cols)-1,
    checked_internal_cell_updates=(len(cols)-2)*P, checked_left_boundary_updates=P,
    last_two_words=cols[-2:]),indent=2))
