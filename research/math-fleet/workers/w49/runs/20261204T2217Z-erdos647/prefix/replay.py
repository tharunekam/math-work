"""Check the stage receipt with tiled integer masks and independent primality tests."""
import json
import math
import hashlib
from pathlib import Path

HERE = Path(__file__).parent
WIDTH = 65536


def check(packet):
    w = packet["W"]
    ks = packet["shifts"]
    assert w == 360360
    assert sorted(ks) == [1,2,3,4,5,6,8,9,10,12,18,20,24]
    for k in ks:
        assert 0 < k and k <= w and w % k == 0
        assert 4 * sum(k % j == 0 for j in range(1,k+1)) > k + 2
    previous_n, previous_t = 97368, 0
    stages = []
    for s in packet["stages"]:
        lo, hi = s["lo_exclusive"], s["hi_inclusive"]
        first, last = s["start_t"], s["end_t"]
        assert lo == previous_n and lo // w + 1 == first == previous_t + 1
        assert last == hi // w and s["count"] == last - first + 1 and first <= last
        previous_n, previous_t = hi, last
        ps = s["rule_primes"]
        assert ps == sorted(set(ps)) and not s["direct"]
        extra = {t: (k, p) for t,k,p in s["exception_hits"]}
        assert len(extra) == s["base_survivors"] == len(s["exception_hits"])
        for t, (k, p) in extra.items():
            assert first <= t <= last and k in ks and p in ps and p > 997
            assert (k*p)**2+k < w*first and (w*t-k) % p == 0
        masks = []
        width = min(WIDTH,last-first+1)
        for p in ps:
            assert p >= 2 and all(p % d for d in range(2, 1 + math.isqrt(p)))
            assert math.gcd(w,p) == 1
            base = 0
            for k in ks:
                if (k*p)**2+k >= w*first:
                    continue
                r = pow(w // k, -1, p)
                # (W/k)*r ≡ 1 because k divides W and p is coprime to W.
                assert (w*r-k)%p == 0
                base |= 1 << r
            span = p
            while span < p+width:
                base |= base << span
                span *= 2
            masks.append((p,base))
        observed = []
        blocks = 0
        for start in range(first,last+1,WIDTH):
            blocks += 1
            length = min(WIDTH,last-start+1)
            target = (1 << length)-1
            hits, small = 0, 0
            for p,m in masks:
                useful = (m >> (start%p)) & target
                hits |= useful
                if p <= 997:
                    small |= useful
            assert hits == target
            missing = small ^ target
            while missing:
                bit = missing & -missing
                observed.append(start + bit.bit_length()-1)
                missing ^= bit
        assert observed == sorted(extra)
        stages.append(dict(start_t=first,end_t=last,endpoints=last-first+1,blocks=blocks,
                           rules=len(ps),max_prime=ps[-1],post997=len(extra),
                           post_extra=0))
    assert previous_n == 10**13 and previous_t == 27750027
    return dict(wheel=w, covered_multipliers=previous_t, block_width=WIDTH,
                covered_blocks=sum(s["blocks"] for s in stages), stages=stages)


if __name__ == '__main__':
    source = (HERE / "stages.json").read_bytes()
    receipt = check(json.loads(source))
    receipt["packet_sha256"] = hashlib.sha256(source).hexdigest()
    print(json.dumps(receipt,indent=2))
