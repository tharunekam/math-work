from itertools import product

def check_counts(ns):
    J = len(ns)
    q = sum(ns)
    v = [J * n - q for n in ns]
    energy = sum(x*x for x in v)
    checked = 0
    for m in range((J+1)//2):
        r = 2*m+1
        k = J-r
        c = sum(ns[j]*ns[j+m] for j in range(m+1,m+1+k))
        S = sum((v[j]+v[j+m])**2 for j in range(m+1,m+1+k))
        deficit = k*q*q - energy - J*J*c
        defect = S-2*J*J*c-2*(energy-k*q*q)
        assert deficit <= 0 or deficit**2 <= 4*q*q*r*energy
        assert defect <= 0 or defect**2 <= 16*q*q*r*energy
        checked += 1
    return checked

checked = 0
for j in range(1,9):
    checked += sum(check_counts(ns) for ns in product(range(4),repeat=j))
print(f"Passed correlation and near-antialignment bounds for {checked} histogram/lag pairs, bin counts 0–3 and 1–8 bins.")
