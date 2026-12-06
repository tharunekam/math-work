"""Replay all macro-index shell phases and high-bit neighbor energies on true Rule 30 rows."""
def build(max_age):
    rows, green = [1], [1]
    for _ in range(max_age):
        x, g = rows[-1], green[-1]
        rows.append((x << 2) ^ ((x << 1) | x))
        green.append(g ^ (g << 1) ^ (g << 2))
    return rows, green

def bit(row, i):
    return 0 if i < 0 else (row >> i) & 1

def run():
    import json
    blocks = (32, 64, 128)
    qcap = 15
    max_age = (qcap+1)*max(blocks)
    rows, green = build(max_age)
    pairs = [x & (x >> 1) for x in rows]
    outputs = []
    for left, right in ((1,1),(3,3),(4,4),(5,4)):
        signatures = []
        for s, mask in enumerate(pairs):
            word = tuple(bit(mask,r) for r in range(left))
            word += tuple(bit(mask,2*s-1-r) for r in range(right))
            signatures.append(word)
        for per in (1,2,4,8,16,32):
            mismatches = [s for s in range(max_age-per+1)
                          if signatures[s] != signatures[s+per]]
            settled = 1 + max(mismatches, default=-1)
            if settled <= 64:
                break
        assert settled <= 64
        for N in blocks:
            lo = max(settled, per+max(left,right+1), left+right+1)
            hi = N-2*per
            if hi < lo or N % per:
                continue
            correct = energy_checks = 0
            for t in range(lo,hi+1):
                c0 = bit(rows[t],t)
                interior = []
                actual = []
                phase0 = None
                for q in range(qcap+1):
                    last = t+q*N
                    cq = bit(rows[last],last)
                    raw_inside = raw_edge = 0
                    for s in range(t,last):
                        d = last-s-1
                        g = green[d]
                        # One physical index j is bit s+j in pairs[s], and bit d+j in green[d].
                        aligned = g >> (d-s) if d>=s else g << (s-d)
                        hits = aligned & pairs[s]
                        innerbits = ((1 << (2*s-right)) - 1) ^ ((1 << left)-1)
                        raw_inside ^= (hits & innerbits).bit_count() & 1
                        raw_edge ^= (hits & ~innerbits).bit_count() & 1
                    assert cq == c0 ^ raw_inside ^ raw_edge
                    if q==1:
                        phase0 = raw_edge
                    if q:
                        assert raw_edge == ((q.bit_count()&1) & phase0)
                    correct += 1
                    interior.append(raw_inside)
                    actual.append(cq)
                for q in range(qcap+1):
                    leaf = [q ^ (1<<a) for a in range(4)]
                    for a in range(4):
                        for b in range(a+1,4):
                            assert actual[leaf[a]] ^ actual[leaf[b]] == interior[leaf[a]] ^ interior[leaf[b]]
                            energy_checks += 1
                    assert sum(1-2*actual[n] for n in leaf)**2 == sum(1-2*interior[n] for n in leaf)**2
                    energy_checks += 1
            outputs.append(dict(N=N, left=left, right=right, rho=per, finite_settling=settled,
                                good_offsets=[lo,hi], phase_checks=correct, energy_checks=energy_checks))
    return outputs

if __name__=="__main__":
    import json
    print(json.dumps(run(),indent=2))
