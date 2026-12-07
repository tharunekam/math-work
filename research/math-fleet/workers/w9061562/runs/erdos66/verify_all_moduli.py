"""Verify finite-period transference with arbitrary target moduli by direct counting."""
import json
from hashlib import sha256
from pathlib import Path
from verify_cyclic_windows import residues, half_sums


def replay(p, k, h, width, targets):
    period = k*p*p
    d = sorted(residues(p,k,h,width))
    lo,hi = half_sums(d,d,period)
    cyclic = [a+b for a,b in zip(lo,hi)]
    results = []
    for modulus in targets:
        chosen = [x+block for block in range(0,modulus,period) for x in d if x+block < modulus]
        exact = [0]*modulus
        for x in chosen:
            for y in chosen:
                exact[(x+y)%modulus] += 1
        max_scaled = 0
        for n, observed in enumerate(exact):
            expected_scaled = (n+1)*cyclic[n%period]+(modulus-1-n)*cyclic[(n+modulus)%period]
            discrepancy_scaled = abs(period*observed-expected_scaled)
            assert discrepancy_scaled <= 2*period*max(cyclic)
            max_scaled = max(max_scaled,discrepancy_scaled)
        results.append(dict(m=modulus,size=len(chosen),min=min(exact),max=max(exact),
                            max_period_scaled_error=max_scaled,error_bound=2*period*max(cyclic)))
    return dict(p=p,K=k,H=h,L=width,period=period,cases=results)


if __name__ == "__main__":
    print(json.dumps(dict(script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          cases=replay(11,3,1,3,[719,726,729,961,1024,1453])),indent=2))
