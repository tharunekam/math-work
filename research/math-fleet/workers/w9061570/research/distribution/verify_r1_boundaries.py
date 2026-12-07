from pathlib import Path
import json
from verify_boundary_examples import prime_from_cert

for row in json.loads(Path(__file__).with_name("r1-boundary-examples.json").read_text()):
    k, d, t = row["k"], row["d"], row["t"]
    q = prime_from_cert(row["q"])
    assert d == 136 + 199*t == len(str(q)) and q > 7 and t >= 0
    Q, rem = divmod(740*10**d+1, 2391)
    assert rem == 0
    N, C = 2401*q, int("74" + str(q) + "1")
    assert C == 740*10**d+10*q+1
    assert str(N) == row["n"] and str(C) == row["code"]
    assert (N == C) == row["fixed"]
    assert N-C == 2391*(q-Q) == int(row["difference"])
    assert q-Q == int(row["prime_distance_from_exact"])
    assert str(N)[:k] == str(C)[:k] and str(N)[-k:] == str(C)[-k:]
    assert len(str(N)) == len(str(C)) >= 2*k
    print(k, t, d, len(str(N)))
