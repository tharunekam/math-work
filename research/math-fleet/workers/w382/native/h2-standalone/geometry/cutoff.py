"""Replay every 22-site half against every split into a live prefix and a bounded suffix."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2]
CAP = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,
       15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24]

def directed(held):
    """Each right fourth point can only complete an increasing AP whose first three sites are left."""
    banned = 0
    for d in range(1,30):
        banned |= (held<<d) & (held<<(2*d)) & (held<<(3*d))
    return ((1<<45)-1) & ~(banned>>45)

def independent(held):
    right = (1<<45)-1
    for a,d,forbidden in TRIPLES:
        if held & a == a:
            right &= ~forbidden
    return right

TRIPLES = [(sum(1<<(a+j*d) for j in range(3)), d, 1<<(a+3*d-45))
           for d in range(1,30) for a in range(45)
           if a+2*d < 45 <= a+3*d < 90]

def main():
    raw = (WORKER/"census/population22.u64le").read_bytes()
    assert sha256(raw).hexdigest() == "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"
    covered = 0
    counts = Counter()
    for word, in struct.iter_unpack("<Q",raw):
        available = directed(word)
        assert independent(word) == available
        success = False
        for k in range(23):
            possible = (available & ((1<<k)-1)).bit_count()
            if possible + CAP[45-k] <= 18:
                counts[k] += 1
                success = True
        covered += success
    print(json.dumps({"profiles":len(raw)//8,"union":covered,"by_cutoff":dict(sorted(counts.items()))},indent=2))

if __name__ == "__main__":
    main()
