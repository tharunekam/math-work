"""Independently check every native representative up to order 16, by integer Bareiss elimination."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULUS = 2**61 - 1

def letter(n):
    state = 1
    for bit in bin(n)[2:]:
        state = ((1, 2), (2, 3), (1, 4), (3, 2))[state-1][int(bit)]
    return state

def determinant(row):
    n = (len(row)+1)//2
    mat = [list(row[i:i+n]) for i in range(n)]
    scale = sign = 1
    for i in range(n-1):
        piv = next((j for j in range(i,n) if mat[j][i]), None)
        if piv is None: return 0
        if piv != i:
            mat[piv], mat[i] = mat[i], mat[piv]
            sign = -sign
        for j in range(i+1,n):
            for l in range(i+1,n):
                val = mat[i][i]*mat[j][l] - mat[j][i]*mat[i][l]
                q,r = divmod(val,scale)
                assert r==0
                mat[j][l] = q
        scale = mat[i][i]
    return sign*mat[-1][-1]

def main():
    native = json.loads((HERE/'small16.json').read_text())
    s = native['tile_length']
    memo = {}
    for pair in native['pairs']:
        k = pair['pair_first_shift']*s
        word = tuple(letter(x) for x in range(k,k+2*s))
        check = 0
        for n in range(1,17):
            for j in range(s):
                f = word[j:j+2*n-1]
                if f not in memo: memo[f] = determinant(f)
                assert memo[f]!=0
                check = (65537*check + memo[f]) % MODULUS
        assert check == pair['small_order_fingerprint']
    print(json.dumps({'all_native_fingerprints_match_direct_integer_elimination':True,
        'distinct_factors_checked_by_exact_determinant':len(memo),
        'orders':list(range(1,17)),
        'representative_windows_counted_with_multiplicity':16*s*len(native['pairs']),
        'native_receipt_sha256':hashlib.sha256((HERE/'small16.json').read_bytes()).hexdigest()}))
if __name__=='__main__': main()
