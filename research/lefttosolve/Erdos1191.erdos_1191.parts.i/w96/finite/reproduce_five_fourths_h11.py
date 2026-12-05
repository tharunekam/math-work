"""Rebuild the coefficient-five-fourths, horizon-eleven Sidon witness without searching."""
import hashlib
import json
import sys
from pathlib import Path

P, G = 2011, 3
M = P*(P-1)
LIMIT = 5*12*4**11//4
EXTRA = [0, 1, 3, 7, 12, 20, 319, 297, 265, 1596, 1528, 1487, 1390, 1380, 1290, 7680, 7622, 7569, 7491, 7356, 7289, 7210, 6866, 6691, 35820, 35757, 35308, 35182, 34986, 34832, 34355, 34298, 34124, 33823, 33409, 737278, 737257, 737184, 736912, 736837, 736657, 736505, 736293]
DIGEST = "3297f189126f932f470876941bd7afdf5c81298ed868356a31c80d2a6013c878"

def construct():
    residues = sorted(
        (1246271*(i+(P-1)*((i-pow(G,i,P))%P))-2222237)%M
        for i in range(P-1))
    marks = []
    sums = bytearray(2*LIMIT+1)
    def add(x):
        if sums[2*x] or any(sums[x+y] for y in marks):
            return False
        sums[2*x] = 1
        for y in marks:
            sums[x+y] = 1
        marks.append(x)
        return True
    for x in EXTRA:
        assert add(x)
    used = set()
    for shift in range(0,LIMIT+1,M):
        for b in residues:
            x = b + shift
            if x > LIMIT:
                break
            if b not in used and add(x):
                used.add(b)
    return sorted(marks)

if __name__ == "__main__":
    marks = construct()
    assert len(marks) == 2049
    selected = marks[:2049]
    data = (json.dumps({"coefficient_numerator":5,"coefficient_denominator":4,"horizon":11,"marks":selected},
                       separators=(",",":"))+"\n").encode()
    assert hashlib.sha256(data).hexdigest()==DIGEST
    assert all(4*selected[2**k] <= 5*(k+1)*4**k for k in range(12))
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_bytes(data)
    print("Reconstructed 2049 marks and the exact 2049-mark certificate:", DIGEST)
