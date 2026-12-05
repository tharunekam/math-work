"""Rebuild the coefficient-one, horizon-ten Sidon witness without searching."""
import hashlib
import json
import sys
from pathlib import Path

P, G = 1039, 3
M = P*(P-1)
LIMIT = 11*4**10
EXTRA = [0,1,3,7,12,20,30,44,65,80,96,204,303,394,512,624,760,823,943,
         1087,1302,1745,1812,1850,2376,2588,2794,4488,5230,5320,6988,7403,8598,13403]
DIGEST = "832fd9e44b15898788c8d04000a713ca61f97bc3fc66fbeef98c45757fb25aed"

def construct():
    residues = sorted(
        (580355*(i+(P-1)*((i-pow(G,i,P))%P))-440450)%M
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
    assert len(marks) == 1045
    selected = marks[:1025]
    data = (json.dumps({"coefficient":1,"horizon":10,"marks":selected},
                       separators=(",",":"))+"\n").encode()
    assert hashlib.sha256(data).hexdigest()==DIGEST
    assert all(selected[2**k] <= (k+1)*4**k for k in range(11))
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_bytes(data)
    print("Reconstructed 1045 marks and the exact 1025-mark certificate:", DIGEST)
