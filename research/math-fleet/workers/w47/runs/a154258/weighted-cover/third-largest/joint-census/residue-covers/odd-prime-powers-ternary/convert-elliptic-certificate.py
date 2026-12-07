"""Convert PARI's ECPP chain and prove its small terminal by Pocklington."""
from ast import literal_eval
from math import gcd
from pathlib import Path
from sympy import factorint
import json
import sys

source, output = map(Path, sys.argv[1:3])
rows = literal_eval(source.read_text().strip())
prime = rows[0][0]
n, t, s, _, _ = rows[-1]
terminal = (n + 1 - t) // s
assert 2 <= terminal < 2**64
proofs = {}

def prove(n):
    if n < 1_000_000 or str(n) in proofs:
        return
    cert = []
    for q, e in factorint(n - 1).items():
        q = int(q)
        prove(q)
        for witness in range(2, n):
            if pow(witness, n-1, n) == 1 and gcd(pow(witness, (n-1)//q, n)-1, n) == 1:
                cert.append([str(q), int(e), str(witness)])
                break
        else:
            raise ValueError(n)
    proofs[str(n)] = cert

prove(terminal)
encoded = [[str(n),str(t),str(s),str(a),[str(x),str(y)]] for n,t,s,a,(x,y) in rows]
output.write_text(json.dumps({"n":str(prime),"cert":encoded,"terminal":str(terminal),
                             "prime_proofs":proofs}, separators=(",",":"))+"\n")
