import json
from pathlib import Path

PARAMETERS = [[3,18,5,265],[4,25,8,88],[5,11,4,98],[6,5,2,52],[7,7,3,20],[8,13,6,26],[9,41,20,21],[10,2,1,7],[12,9,5,23],[16,13,8,12],[20,3,2,23],[24,10,7,14]]

def verify():
    rows = []
    for s, u, v, n in PARAMETERS:
        q = (v * s**2)**s
        p = u**s * (s - 1)**(2 * (s - 1))
        assert q <= p and v * s**2 <= u * (s - 1)**2
        assert 2 * (n + 1) * q**n <= p**n
        assert 2 * n * q**(n - 1) > p**(n - 1)
        assert q * (n + 2) <= p * (n + 1)
        for r in range(s):
            k = s * n + r
            assert 2*(n+1)*(v*s**2)**k <= u**k*(s-1)**(2*(k-n))
        rows.append(dict(s=s, u=u, v=v, n=n, cutoff=s*n, rn=s*s, rd=s-1,
                         P=str(p), Q=str(q), zero_slack=False,
                         slope_slack=str(p*(n+1)-q*(n+2)), previous_first_fails=True))
    return rows

if __name__ == "__main__":
    checked = verify()
    expected = json.loads(Path(__file__).with_name("level_certificates.json").read_text())
    assert checked == expected
    print(f"{len(checked)} exact level rows, {sum(r['s'] for r in checked)} initial residues, all passed")
