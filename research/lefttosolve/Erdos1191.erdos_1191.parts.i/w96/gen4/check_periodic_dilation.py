"""Exhaustively check the two-consecutive-marks residue bound for small moduli."""

def sum_mask(residues, modulus):
    result = 0
    for i in residues:
        for j in residues:
            result |= 1 << ((i+j) % modulus)
    return result


def allowed(mask, modulus):
    residues = [i for i in range(modulus) if mask & (1 << i)]
    translated = ((mask << 1) & ((1 << modulus)-1)) | (mask >> (modulus-1))
    return not (sum_mask(residues, modulus) & (mask | translated))


for modulus in range(1, 18):
    bound = modulus // 3
    example = sum(1 << i for i in range(bound+1, 2*bound+1))
    assert allowed(example, modulus)
    assert not any(allowed(s, modulus) for s in range(1 << modulus)
                   if s.bit_count() > bound)
print("All extremal cardinalities agree with floor(M/3) for 1 <= M <= 17.")
