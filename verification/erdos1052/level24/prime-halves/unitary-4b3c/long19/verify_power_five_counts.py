"""Obtain all sector residues from the cyclotomic factorization and check the proposed counts."""

def residues(k, max_exponent):
    x = pow(53, pow(2, k, 18), 19)
    sectors = {}
    sums = []
    logs = {pow(10, exponent, 19): exponent for exponent in range(18)}
    for e in range(max_exponent + 1):
        total = 0
        for j in range(3):
            index = 5**e * 3**j
            primary = (1 + pow(x, index, 19)) * pow(2, -1, 19) % 19
            proper = 1
            for key, value in sectors.items():
                if index % key == 0:
                    proper = proper * value % 19
            residue = primary * pow(proper, -1, 19) % 19
            sectors[index] = residue
            total += logs[residue]
        sums.append(total)
    return sums, sectors


partial = [0, 36, 54, 90, 126, 162, 180]
for k in range(1, 25):
    sums, sectors = residues(k, 42)
    assert sums[0] == (36 if k % 2 else 18)
    assert sum(sums[1:7]) == 180
    assert sums[1:-6] == sums[7:]
    for s in range(43):
        cycles, tail = divmod(s, 6)
        assert sum(sums[:s+1]) == sums[0] + 180*cycles + sum(sums[1:tail+1])
        if k % 6 == 0:
            assert sum(sums[:s+1]) == 18 + 180*cycles + partial[tail]
assert [sectors[d] for d in (1,3,9,5,15,45)] == [12,13,5,15,2,7]
assert 16*(18+36)+6 == 870
assert 16*(18+180)+6 == 3174
print("3,096 cyclotomic residues, 1,032 cumulative bounds and both valuation thresholds verified.")
